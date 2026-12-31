"""Build the pinned public host dispatch and exercise its Python entry in isolation."""
import ast
from hashlib import sha256
import importlib
import json
import os
from pathlib import Path
import sys
from typing import Any, Dict, Optional
from urllib.request import urlopen

REV = "36a6ce44f6f6738c853e6e56ae12300fef2f46ea"
FILES = {
    "csrc/arch/gfx936_gfx938_shared/asm_m_grouped_w16a16_gemm_nt_contiguous.cu":
        "e70f5d6465f12f96b7429b41268c4432121dd080696ca9772963a8eeece95456",
    "csrc/include/asm_m_grouped_w16a16_gemm_nt_contiguous.h":
        "f38b9aaaa99237bec8c9080845c8dfd76d68a51b6f5ecab26a07692facc56824",
    "csrc/include/hip_common.h":
        "69b4794d804fc6fe270abaacac327391c83a919269c80de87e3f4d583ea8d5c2",
    "deepgemm/hsa/gfx938/DeepGemm_W16A16_BF16_PERCHANNEL_ASM_TN_MT256X256X64_BF16.co":
        "dd8aba6f6d81802fc850e24e541b44d76dafaf9f35c44d7bed7d8b158b7875d9",
    "deepgemm/hsa/gfx938/DeepGemm_W16A16_FP16_PERCHANNEL_ASM_TN_MT256X256X64_FP16.co":
        "c0be27f955ab13662f225e70010176fdfa6a17e5a3818ca7f9d6400a6ff0a996",
    "deepgemm/m_group_gemm_nt_contiguous.py":
        "5ecb63304916741c5fa559d79d66add0d353a1adf9abdb9d1884b37abaa0cbe7",
}
PY_NAME = "m_grouped_bf16_gemm_nt_contiguous"
ROOT = Path.cwd()


def inputs(fetch):
    for name, digest in FILES.items():
        path = ROOT / Path(name).name
        if fetch and not path.exists():
            with urlopen(f"https://raw.githubusercontent.com/HYGON-AI/deepgemm-das/{REV}/{name}",
                         timeout=30) as remote:
                data = remote.read(1 << 20)
        else:
            data = path.read_bytes()
        if sha256(data).hexdigest() != digest:
            raise SystemExit(f"wrong input {name}")
        if not path.exists():
            with path.open("xb") as dest:
                dest.write(data)


def build():
    os.environ.update(HIP_VISIBLE_DEVICES="-1", PYTORCH_ROCM_ARCH="gfx938", MAX_JOBS="1")
    from torch.utils.cpp_extension import load
    target = ROOT / "build"
    target.mkdir(exist_ok=True)
    src = ROOT / "binding.cu"
    original = (ROOT / "asm_m_grouped_w16a16_gemm_nt_contiguous.cu").read_text()
    src.write_text(original + """
PYBIND11_MODULE(TORCH_EXTENSION_NAME, m) {
    m.def("m_grouped_w16a16_gemm_nt_contiguous", &deepgemm::m_grouped_w16a16_gemm_nt_contiguous);
}
""")
    load(name="group_dispatch", sources=[str(src)], extra_include_paths=[str(ROOT)],
         build_directory=str(target), verbose=True, extra_cuda_cflags=["-O1"])


def run():
    if not os.environ.get("HIP_VISIBLE_DEVICES", "").isdigit():
        raise SystemExit("select a single pre-checked idle gfx938")
    import torch
    if torch.cuda.device_count() != 1 or not torch.cuda.get_device_properties(0).gcnArchName.startswith("gfx938"):
        raise SystemExit("expected one visible gfx938")
    torch.set_num_threads(2)
    os.environ["DEEPGEMM_ASM_DIR"] = str(ROOT) + "/"
    sys.path.insert(0, str(ROOT / "build"))
    op = importlib.import_module("group_dispatch")
    # Execute just the pinned public function. Other extension bindings,
    # package defaults and initialization hooks are deliberately out of scope.
    tree = ast.parse((ROOT / "m_group_gemm_nt_contiguous.py").read_text())
    fn, = [f for f in tree.body if isinstance(f, ast.FunctionDef) and f.name == PY_NAME]
    env = dict(torch=torch, op=op, Dict=Dict, Optional=Optional, Any=Any)
    exec(compile(ast.Module(body=[fn], type_ignores=[]), "<pinned DeepGEMM>", "exec"), env)
    launch = env[PY_NAME]
    w = torch.arange(1, 5, dtype=torch.bfloat16).view(4, 1, 1).expand(4, 4096, 4096).contiguous().cuda()
    result = {}
    for name, layout in [
        ("uniform0", [0]*256), ("uniform1", [1]*256), ("aligned256", [0]*256+[1]*256),
        ("padding1", [0,-1]+[0]*254), ("tail128", [0]*128+[-1]*128),
        ("switch128", [0]*128+[1]*128), ("reverse128", [1]*128+[0]*128),
    ]:
        m = len(layout)
        x = torch.ones(m, 4096, dtype=torch.bfloat16).cuda()
        ids = torch.tensor(layout, dtype=torch.int32)
        mem = torch.full((m+2,4096), -1, dtype=torch.bfloat16).cuda()
        y = launch(x, w, mem[1:-1], ids.cuda())
        torch.cuda.synchronize()
        out = y.cpu().float()
        valid = ids >= 0
        row = (ids+1)*4096
        head = row[torch.arange(m)//256*256]
        wrong = (out != row[:,None]) & valid[:,None]
        first = wrong.nonzero()[0].tolist() if wrong.any() else None
        guard = int((mem[[0,-1]].cpu() != -1).sum())
        result[name] = dict(wrong_row=int(wrong.sum()), first=first,
                            wrong_head=int(((out != head[:,None]) & valid[:,None]).sum()),
                            padding_zero=int((out[~valid] == 0).sum()), guard=guard,
                            row128=float(out[128,0]))
        if guard or (name in ("uniform0", "uniform1", "aligned256") and wrong.any()):
            raise RuntimeError(result)
    print(json.dumps(dict(rev=REV, torch=torch.__version__, cases=result), sort_keys=True))


if __name__ == "__main__":
    action, = sys.argv[1:]
    inputs(action == "fetch")
    if action == "build":
        build()
    elif action == "run":
        run()
    elif action != "fetch":
        raise SystemExit("expected fetch, build or run")
