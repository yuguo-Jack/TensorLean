"""Prepare only the reviewed upstream device body. No DTK or GPU required."""

import argparse
from hashlib import sha256
from pathlib import Path
from urllib.request import urlopen

REV = "36a6ce44f6f6738c853e6e56ae12300fef2f46ea"
FILE = "csrc/arch/gfx936_gfx938_shared/m_grouped_bf16_gemm_nt_masked/bm64_bn256_bk128_prefetch.inc.cuh"
URL = f"https://raw.githubusercontent.com/HYGON-AI/deepgemm-das/{REV}/{FILE}"
SOURCE = "cf0480666b1d285c29f365c831aa884ff3701ca30b72ca51b8b5bd8f810b8b22"
DEVICE = "a17fd6d1473965173e6baa32a74a9d8b0bb521df83b8c85ddf032a1b79cc8d4b"


def extract(raw):
    if sha256(raw).hexdigest() != SOURCE:
        raise ValueError("unexpected source hash; use the pinned commit and LF")
    start = raw.index(b"#include <hip/hip_bf16.h>")
    end = raw.index(b"void launch(torch::Tensor input,")
    code = raw[start:end] + b"\n}\n"
    if sha256(code).hexdigest() != DEVICE:
        raise ValueError("unexpected device source")
    return code


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--source", type=Path, help="use an existing copy instead of HTTPS"
    )
    parser.add_argument("--out", type=Path, default=Path("hygon_tmp/masked"))
    args = parser.parse_args()
    if args.source is None:
        with urlopen(URL, timeout=30) as response:
            data = response.read(65536)
    else:
        data = args.source.read_bytes()
    body = extract(data)
    args.out.mkdir(parents=True, exist_ok=True)
    target = args.out / "kernel.hip"
    if target.exists() and target.read_bytes() != body:
        raise SystemExit("refusing to overwrite modified device source")
    target.write_bytes(body)
    print(REV, SOURCE, DEVICE, target)
