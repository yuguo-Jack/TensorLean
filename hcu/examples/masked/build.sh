#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/../..
export HIP_VISIBLE_DEVICES=-1
out=${1:-hygon_tmp/masked}
mkdir -p "$out/tmp"
export TMPDIR="$(cd "$out/tmp" && pwd)"
cp examples/masked/run.cpp "$out/whole.cpp"
cd "$out"
echo "a17fd6d1473965173e6baa32a74a9d8b0bb521df83b8c85ddf032a1b79cc8d4b  kernel.hip" | sha256sum -c -
hipcc --genco --offload-arch=gfx938 -std=c++17 -O3 kernel.hip -o kernel.bundle
clang-offload-bundler --type=o --unbundle --targets=hipv4-amdgcn-amd-amdhsa--gfx938 \
    --input=kernel.bundle --output=kernel.co
"${OBJDUMP:-/opt/dtk/aillvm/bin/llvm-objdump}" --mcpu=gfx938 -d kernel.co > kernel.asm
hipcc --offload-arch=gfx938 -std=c++17 -O3 whole.cpp -o probe
sha256sum kernel.co kernel.asm probe
echo "608cf22bf1080cc17ed832f3add56f4a85a3a53ea00e0ea6b83f4e41f7192c8a  kernel.co" | sha256sum -c -
