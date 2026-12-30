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
    parser.add_argument(
        "--dispatcher",
        action="store_true",
        help="also fetch both complete kernels and the dispatch header",
    )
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
    if args.dispatcher:
        required = {
            Path(FILE).name: SOURCE,
            "bm64_bn256_bk128_small_m.inc.cuh": "1643a53ea58795e06c38b225a60d655813926edfcb06d10161d918ba1d918e38",
            "dispatch.inc.cuh": "ac0c7f4971a48436f1a2aa7867b4a60b25ad853ef955a8b8df304af5e4db5c52",
        }
        for name, expected in required.items():
            if name == Path(FILE).name:
                raw = data
            elif args.source:
                raw = args.source.with_name(name).read_bytes()
            else:
                with urlopen(
                    URL.rsplit("/", 1)[0] + "/" + name, timeout=30
                ) as response:
                    raw = response.read(65536)
            dest = args.out / name
            if sha256(raw).hexdigest() != expected or (
                dest.exists() and dest.read_bytes() != raw
            ):
                raise SystemExit("unexpected or modified source: " + name)
            dest.write_bytes(raw)
            print(name, expected)
