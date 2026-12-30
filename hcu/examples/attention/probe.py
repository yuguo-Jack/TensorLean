"""Small differential tests of the installed FlashAttention application entry points."""

import hashlib
import importlib.metadata
import json
import math
import os
from pathlib import Path

if not os.environ.get("HIP_VISIBLE_DEVICES", "").isdigit():
    raise SystemExit("require a single pre-checked idle device")

import torch
from flash_attn import flash_attn_func, flash_attn_varlen_func

torch.set_num_threads(2)
if torch.cuda.device_count() != 1 or not torch.cuda.get_device_properties(
    0
).gcnArchName.startswith("gfx938"):
    raise SystemExit("expected one visible gfx938")
torch.manual_seed(73571)


def cpu(q, k, v, causal, window):
    # [batch, time, heads, width]. Repeating KV heads under autograd also
    # checks that grouped gradients sum over the correct query heads.
    copies = q.size(2) // k.size(2)
    kk, vv = [t.repeat_interleave(copies, dim=2) for t in (k, v)]
    z = torch.einsum("bihd,bjhd->bhij", q, kk) / math.sqrt(q.size(-1))
    align = torch.arange(q.size(1))[:, None] + k.size(1) - q.size(1)
    cols = torch.arange(k.size(1))[None, :]
    mask = torch.ones_like(z, dtype=torch.bool)
    if causal:
        mask &= cols <= align
    if window[0] >= 0:
        mask &= cols >= align - window[0]
    if window[1] >= 0:
        mask &= cols <= align + window[1]
    nonempty = mask.any(dim=-1, keepdim=True)
    safe = torch.where(nonempty, z.masked_fill(~mask, -torch.inf), 0.0)
    p = torch.softmax(safe, dim=-1) * mask
    return torch.einsum("bhij,bjhd->bihd", p, vv)


def run(
    name, qs, ks, h, hk, d, causal, window=(-1, -1), back=True, dtype=torch.bfloat16
):
    def tensor(n, heads):
        return (
            (torch.randn(1, n, heads, d) * 0.6).to(dtype).double().requires_grad_(back)
        )

    vals = [tensor(sum(qs), h), tensor(sum(ks), hk), tensor(sum(ks), hk)]
    blocks = [v.split(s, dim=1) for v, s in zip(vals, [qs, ks, ks])]
    ref = torch.cat([cpu(q, k, v, causal, window) for q, k, v in zip(*blocks)], dim=1)
    dev = [x.detach().to("cuda", dtype).requires_grad_(back) for x in vals]
    if len(qs) > 1:

        def offsets(ns):
            return torch.tensor([0] + ns).cumsum(0).to("cuda", torch.int32)

        out = flash_attn_varlen_func(
            *[x.squeeze(0) for x in dev],
            offsets(qs),
            offsets(ks),
            max(qs),
            max(ks),
            causal=causal,
            window_size=window,
        ).unsqueeze(0)
    else:
        out = flash_attn_func(*dev, causal=causal, window_size=window)
    if back:
        grad = (torch.randn_like(ref) * 0.25).to(dtype)
        ref.backward(grad.double())
        out.backward(grad.cuda())
    torch.cuda.synchronize()
    results = {}
    pairs = [("out", ref, out)]
    if back:
        pairs.extend(
            (label, x.grad, y.grad)
            for label, x, y in zip(("dq", "dk", "dv"), vals, dev)
        )
    for label, x, y in pairs:
        actual = y.detach().cpu().double()
        if x.shape != actual.shape or not torch.isfinite(actual).all():
            raise ValueError(name)
        diff = (x - actual).abs()
        # Regression thresholds only. No claim of a hardware-wide bound.
        unit = 0.008 if dtype == torch.bfloat16 else 0.001
        violations = int((diff > unit * (1 + 2 * x.abs())).sum())
        if causal and len(qs) == 1 and qs[0] > ks[0] and label in ("out", "dq"):
            if actual[:, : qs[0] - ks[0]].count_nonzero():
                raise ValueError("nonzero fully masked row")
        results[label] = dict(
            count=x.numel(),
            maximum=diff.max().item(),
            rms=diff.square().mean().sqrt().item(),
            violations=violations,
        )
    print(name, results, flush=True)
    return dict(
        name=name,
        qs=qs,
        ks=ks,
        h=h,
        hk=hk,
        d=d,
        causal=causal,
        window=window,
        dtype=str(dtype),
        checks=results,
    )


if __name__ == "__main__":
    result = dict(
        version=importlib.metadata.version("flash_attn"),
        torch=torch.__version__,
        source=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        cases=[],
    )
    for args in [
        ("dense", [128], [128], 2, 2, 64, False),
        ("causal", [129], [129], 2, 2, 128, True),
        ("gqa", [33], [131], 4, 2, 64, True),
        ("empty_prefix", [67], [49], 2, 2, 64, True),
        ("local", [64], [96], 2, 2, 64, False, (11, 3), True, torch.float16),
        ("varlen", [15, 64, 37], [33, 64, 97], 4, 2, 64, True),
    ]:
        result["cases"].append(run(*args))
        Path("observations.json").write_text(json.dumps(result, indent=2) + "\n")
    if any(c["violations"] for r in result["cases"] for c in r["checks"].values()):
        raise SystemExit("numeric discrepancy")
