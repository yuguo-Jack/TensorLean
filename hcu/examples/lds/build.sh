#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/../..
export HIP_VISIBLE_DEVICES=-1
out="hygon_tmp/lds"
mkdir -p "$out/tmp"
export TMPDIR="$PWD/$out/tmp"
hipcc -std=c++17 --offload-arch=gfx938 examples/lds/run.cpp -o "$out/probe"
hipcc --genco --offload-arch=gfx938 -O3 examples/lds/pingpong.hip -o "$out/pingpong.bundle"
clang-offload-bundler --type=o --unbundle --targets=hipv4-amdgcn-amd-amdhsa--gfx938 \
    --input="$out/pingpong.bundle" --output="$out/pingpong.co"
"${OBJDUMP:-/opt/dtk/aillvm/bin/llvm-objdump}" --mcpu=gfx938 -d "$out/pingpong.co" > "$out/pingpong.asm"
for op in ds_write ds_read s_barrier s_waitcnt; do
    grep -i "$op" "$out/pingpong.asm"
done
sha256sum "$out/pingpong.co"
