#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/../..
export HIP_VISIBLE_DEVICES=-1
out=hygon_tmp/memory
mkdir -p "$out/tmp"
export TMPDIR="$PWD/$out/tmp"
hipcc -std=c++17 --offload-arch=gfx938 examples/memory/run.cpp -o "$out/probe"
hipcc --genco --offload-arch=gfx938 -O3 examples/memory/memory.hip -o "$out/memory.bundle"
clang-offload-bundler --type=o --unbundle --targets=hipv4-amdgcn-amd-amdhsa--gfx938 \
    --input="$out/memory.bundle" --output="$out/memory.co"
/opt/dtk/aillvm/bin/llvm-objdump --mcpu=gfx938 -d "$out/memory.co" > "$out/memory.asm"
sha256sum "$out/memory.co"
