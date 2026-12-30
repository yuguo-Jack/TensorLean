#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/../..
export HIP_VISIBLE_DEVICES=-1
out=${1:-hygon_tmp/masked}
mkdir -p "$out/tmp"
export TMPDIR="$(cd "$out/tmp" && pwd)"
cp examples/masked/dispatcher.hip "$out/"
cd "$out"
sha256sum -c <<'SUM'
cf0480666b1d285c29f365c831aa884ff3701ca30b72ca51b8b5bd8f810b8b22  bm64_bn256_bk128_prefetch.inc.cuh
1643a53ea58795e06c38b225a60d655813926edfcb06d10161d918ba1d918e38  bm64_bn256_bk128_small_m.inc.cuh
ac0c7f4971a48436f1a2aa7867b4a60b25ad853ef955a8b8df304af5e4db5c52  dispatch.inc.cuh
SUM
# Translate the two host-only include paths in the generated build tree.
mkdir -p hipified
cp dispatcher.hip dispatch.inc.cuh hipified/
for f in bm64_bn256_bk128_{small_m,prefetch}.inc.cuh; do
    sed -e 's@ATen/cuda/CUDAContext.h@ATen/hip/HIPContext.h@' \
        -e 's@c10/cuda/CUDAGuard.h@c10/hip/HIPGuard.h@' "$f" > "hipified/$f"
done
torch="$(python -c 'import torch,os; print(os.path.dirname(torch.__file__))')"
abi="$(python -c 'import torch; print(int(torch._C._GLIBCXX_USE_CXX11_ABI))')"
py="$(python -c 'import sysconfig; print(sysconfig.get_path("include"))')"
hipcc -std=c++17 --offload-arch=gfx938 -O3 -Wno-return-type-void-func -fPIC -shared \
    -D_GLIBCXX_USE_CXX11_ABI="$abi" -DUSE_ROCM=1 \
    -I"$py" -I"$torch/include" -I"$torch/include/torch/csrc/api/include" hipified/dispatcher.hip \
    -L"$torch/lib" -lc10 -lc10_hip -ltorch -ltorch_cpu -ltorch_hip -ltorch_python \
    -o hcu_masked_dispatch.so
sha256sum hcu_masked_dispatch.so
