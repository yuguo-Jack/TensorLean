"""Check row masking and scale sources independently through the pinned C++ dispatch."""
import importlib
import json
import os
import sys

import dispatch_probe as dispatch


def main():
    dispatch.inputs(False)
    if not os.environ.get("HIP_VISIBLE_DEVICES", "").isdigit():
        raise SystemExit("select one pre-checked idle gfx938")
    import torch
    if torch.cuda.device_count() != 1 or not torch.cuda.get_device_properties(0).gcnArchName.startswith("gfx938"):
        raise SystemExit("expected one visible gfx938")
    torch.set_num_threads(2)
    os.environ["DEEPGEMM_ASM_DIR"] = str(dispatch.ROOT) + "/"
    sys.path.insert(0, str(dispatch.ROOT / "build"))
    launch = importlib.import_module("group_dispatch").m_grouped_w16a16_gemm_nt_contiguous
    # With identical experts any distinction comes from the weight scaler.
    w = torch.ones(4, 4096, 4096, dtype=torch.bfloat16).cuda()
    sw = (1 + torch.arange(4096)[None, :] % 31 + 32 * torch.arange(4)[:, None]).float()
    result = {}
    for name, layout in [
        ("uniform3", [3]*256), ("aligned256", [2]*256+[1]*256),
        ("switch128", [0]*128+[1]*128), ("reverse128", [1]*128+[0]*128),
        ("last", [0]*255+[3]), ("padding1", [2,-1]+[2]*254),
    ]:
        m = len(layout)
        ids = torch.tensor(layout, dtype=torch.int32)
        sx = (1 + torch.arange(m) % 17).float()
        x = torch.ones(m, 4096, dtype=torch.bfloat16).cuda()
        mem = torch.full((m+2,4096), -1, dtype=torch.bfloat16).cuda()
        y = launch(x, w, mem[1:-1], sx.cuda(), sw.cuda(), ids.cuda(), 1000)
        torch.cuda.synchronize()
        actual = y.cpu().float()
        valid = ids >= 0

        def reference(index):
            coeff = sx[:, None] * sw[index.clamp_min(0).long()]
            # All intermediate integers are exact FP32. Use CPU conversion.
            return torch.where(valid[:, None], coeff*4096, 0).bfloat16().float()

        row = reference(ids)
        head = reference(ids[torch.arange(m)//256*256])
        wrong = (actual != row) & valid[:, None]
        first = wrong.nonzero()[0].tolist() if wrong.any() else None
        guard = int((mem[[0,-1]].cpu() != -1).sum())
        result[name] = dict(first=first, wrong_row=int(wrong.sum()),
                            wrong_head=int(((actual != head) & valid[:, None]).sum()),
                            padding_nonzero=int((actual[~valid] != 0).sum()), guard=guard,
                            first_value=float(actual[tuple(first)]) if first else None,
                            first_expected=float(row[tuple(first)]) if first else None)
        if guard:
            raise RuntimeError(result)
    print(json.dumps(dict(rev=dispatch.REV, torch=torch.__version__, cases=result), sort_keys=True))


if __name__ == "__main__":
    main()
