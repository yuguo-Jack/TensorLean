"""Call the pinned upstream C++ dispatch entry via a minimal torch binding."""

import hashlib
import json
import os
from pathlib import Path
import sys

if not os.environ.get("HIP_VISIBLE_DEVICES", "").isdigit():
    raise SystemExit("one pre-checked idle card is required")
if "DEEPGEMM_BF16_MASKED_BLOCKS_PER_CU" in os.environ:
    raise SystemExit("clear the blocks-per-CU override")
import torch

sys.path.insert(0, str(Path.cwd()))
import hcu_masked_dispatch as ext  # noqa: E402

torch.set_num_threads(2)
if torch.cuda.device_count() != 1:
    raise SystemExit("one visible card required")
prop = torch.cuda.get_device_properties(0)
if not prop.gcnArchName.startswith("gfx938") or prop.multi_processor_count != 64:
    raise SystemExit("expected gfx938 with 64 CUs")


def run():
    e, m, n, k = 2, 129, 512, 640
    gen = torch.Generator().manual_seed(314159)
    a = torch.randint(-3, 4, (e, m, k), generator=gen).to(torch.bfloat16)
    b = torch.randint(-3, 4, (e, n, k), generator=gen).to(torch.bfloat16)
    counts = torch.tensor([129, 67], dtype=torch.int32)
    # Logical B[e,j,k] -> the packed element consumed by each wave.
    j = torch.arange(n)[:, None]
    t = torch.arange(k)[None, :]
    q = j // 32 * 32 + (j % 2) * 16 + (j % 8) // 2 * 4 + (j % 32) // 8
    p = (((t // 32 * (n // 16) + q // 16) * 4 + t % 32 // 8) * 16 + q % 16) * 8 + t % 8
    if not torch.equal(p.flatten().sort().values, torch.arange(n * k)):
        raise ValueError("not a permutation")
    packed = torch.empty_like(b)
    packed.view(e, -1)[:, p.flatten()] = b.view(e, -1)
    ref = (a.double() @ b.double().transpose(1, 2)).bfloat16()
    ref[1, 67:128] = 0
    ref[1, 128:] = 777.0
    device = [v.cuda() for v in (a, packed, counts)]
    runs = []
    for mode, expected_m in [(2000, 64), (2000, 65), (2001, 65), (2002, 64)]:
        original = torch.full((e * m * n + 16,), 777.0, dtype=torch.bfloat16)
        out = original.cuda()
        dest = out[8:-8].view(e, m, n)
        ret = ext.launch(device[0], device[1], dest, device[2], expected_m, mode)
        torch.cuda.synchronize()
        got = out.cpu()
        if (
            ret.data_ptr() != dest.data_ptr()
            or not torch.equal(got[:8], original[:8])
            or not torch.equal(got[-8:], original[-8:])
        ):
            raise ValueError("output identity/guard")
        if any(
            not torch.equal(x.cpu(), y) for x, y in zip(device, (a, packed, counts))
        ):
            raise ValueError("input changed")
        diff = got[8:-8].view(e, m, n).view(torch.int16) != ref.view(torch.int16)
        valid = int(diff[0].sum() + diff[1, :67].sum())
        runs.append(
            dict(
                mode=mode,
                expected_m=expected_m,
                valid=valid,
                tail=int(diff[1, 67:128].sum()),
                untouched=int(diff[1, 128:].sum()),
            )
        )
    meta = dict(
        torch=torch.__version__,
        ext=hashlib.sha256(Path(ext.__file__).read_bytes()).hexdigest(),
        probe=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        cases=runs,
    )
    Path("launches.json").write_text(json.dumps(meta, indent=2) + "\n")
    print(runs)
    if any(r["valid"] or r["tail"] or r["untouched"] for r in runs):
        raise ValueError("unexpected output")


if __name__ == "__main__":
    run()
