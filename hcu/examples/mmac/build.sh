#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/../..
export HIP_VISIBLE_DEVICES=-1
out="hygon_tmp/mmac"
mkdir -p "$out/tmp"
export TMPDIR="$PWD/$out/tmp"
hipcc -std=c++17 --offload-arch=gfx938 examples/mmac/run.cpp -o "$out/probe"
hipcc --genco --offload-arch=gfx938 -O3 examples/mmac/basis.hip -o "$out/basis.bundle"
clang-offload-bundler --type=o --unbundle --targets=hipv4-amdgcn-amd-amdhsa--gfx938 \
    --input="$out/basis.bundle" --output="$out/basis.co"
"${OBJDUMP:-/opt/dtk/aillvm/bin/llvm-objdump}" --mcpu=gfx938 -d "$out/basis.co" > "$out/basis.asm"
python3 examples/mmac/check_spacing.py "$out/basis.asm"
sha256sum "$out/basis.co"
