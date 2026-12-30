#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/../..
export HIP_VISIBLE_DEVICES=-1
out=hygon_tmp/tile
mkdir -p "$out/tmp"
export TMPDIR="$PWD/$out/tmp"
hipcc -std=c++17 --offload-arch=gfx938 examples/tile/run.cpp -o "$out/probe"
hipcc --genco --offload-arch=gfx938 -O3 examples/tile/tile.hip -o "$out/tile.bundle"
clang-offload-bundler --type=o --unbundle --targets=hipv4-amdgcn-amd-amdhsa--gfx938 \
    --input="$out/tile.bundle" --output="$out/tile.co"
/opt/dtk/aillvm/bin/llvm-objdump --mcpu=gfx938 -d "$out/tile.co" > "$out/tile.asm"
sha256sum "$out/tile.co"
cat "$out/tile.asm"
