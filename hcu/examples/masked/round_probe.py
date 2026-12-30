"""Run from the directory containing the pinned public Torch extension."""

from hashlib import sha256
import json
import os
from pathlib import Path
import sys

if not os.environ.get("HIP_VISIBLE_DEVICES", "").isdigit():
    raise SystemExit("set one verified idle device")
if "DEEPGEMM_BF16_MASKED_BLOCKS_PER_CU" in os.environ:
    raise SystemExit("remove the grid override")
import torch

sys.path[:0] = [str(Path(__file__).resolve().parents[2]), str(Path.cwd())]
from hcu_verify import rounding as r  # noqa: E402
import hcu_masked_dispatch as ext  # noqa: E402

torch.set_num_threads(2)


def run():
    if torch.cuda.device_count() != 1:
        raise ValueError("expected one device")
    props = torch.cuda.get_device_properties(0)
    if not props.gcnArchName.startswith("gfx938") or props.multi_processor_count != 64:
        raise ValueError("expected 64 CU gfx938")
    e, m, n, k = r.E, r.M, r.N, r.K
    a = torch.ones(e, m, k, dtype=torch.bfloat16)
    physical = torch.tensor(list(r.vectors()), dtype=torch.bfloat16).view(e, n, k)
    order = torch.tensor([r.logical(i) for i in range(k)])
    if not torch.equal(order.sort().values, torch.arange(k)):
        raise ValueError("invalid MMAC order")
    b = torch.empty_like(physical)
    b[:, :, order] = physical
    j = torch.arange(n)[:, None]
    t = torch.arange(k)[None, :]
    q = j // 32 * 32 + (j % 2) * 16 + (j % 8) // 2 * 4 + (j % 32) // 8
    p = (((t // 32 * (n // 16) + q // 16) * 4 + t % 32 // 8) * 16 + q % 16) * 8 + t % 8
    if not torch.equal(p.flatten().sort().values, torch.arange(n * k)):
        raise ValueError("invalid B packing")
    packed = torch.empty_like(b)
    packed.view(e, -1)[:, p.flatten()] = b.view(e, -1)
    inputs = (a, packed, torch.tensor([129, 67], dtype=torch.int32))
    dev = [x.cuda() for x in inputs]
    modes = [2001, 2002]
    raw = []
    for mode in modes:
        out = torch.full((e * m * n + 16,), 776.0, dtype=torch.bfloat16).cuda()
        dest = out[8:-8].view(e, m, n)
        ret = ext.launch(dev[0], dev[1], dest, dev[2], 64, mode)
        torch.cuda.synchronize()
        got = out.cpu()
        if ret.data_ptr() != dest.data_ptr() or not bool(
            (got[:8] == 776).all() and (got[-8:] == 776).all()
        ):
            raise ValueError("guard/identity")
        if any(not torch.equal(x, y.cpu()) for x, y in zip(inputs, dev)):
            raise ValueError("input changed")
        y = got[8:-8].view(e, m, n)
        if not bool(
            (y[1, 67:128].view(torch.int16) == 0).all() and (y[1, 128:] == 776).all()
        ):
            raise ValueError("masked write")
        rows = y[:, 0, :].contiguous().view(torch.int16)
        for expert, valid in enumerate((129, 67)):
            if not (y[expert, :valid].view(torch.int16) == rows[expert]).all():
                raise ValueError("nonuniform rows")
        raw.append(rows.numpy().astype("<i2").tobytes().hex())
    if raw[0] != raw[1]:
        raise ValueError("the two modes disagree")
    report = dict(
        ext=sha256(Path(ext.__file__).read_bytes()).hexdigest(),
        probe=sha256(Path(__file__).read_bytes()).hexdigest(),
        vectors=sha256(Path(r.__file__).read_bytes()).hexdigest(),
        shape=[e, m, n, k],
        modes=modes,
        checked=[100352, 31232, 512],
        words=raw[0],
    )
    with Path("rounds.json").open("x") as f:
        json.dump(report, f, indent=2)
        f.write("\n")


if __name__ == "__main__":
    run()
