#!/usr/bin/env bash
# Run in a DTK shell. The offline compiler needs no GPU.
set -euo pipefail
cd "$(dirname "$0")"/../..
export HIP_VISIBLE_DEVICES=-1
out="${1:-hygon_tmp/copy}"
mkdir -p "$out"/tmp
export TMPDIR="$(cd "$out"/tmp && pwd)"
objdump="${OBJDUMP:-/opt/dtk/aillvm/bin/llvm-objdump}"
hipcc --version > "$out/compiler.txt"
hipcc -std=c++17 --offload-arch=gfx938 examples/copy/run.cpp -o "$out/probe"
for n in 31 32 33 34 63 64 65; do
    dst="$out/copy$n"
    hipcc --genco --offload-arch=gfx938 -O3 -DLIMIT="$n" examples/copy/copy.hip -o "$dst.bundle"
    clang-offload-bundler --type=o --unbundle --targets=hipv4-amdgcn-amd-amdhsa--gfx938 \
        --input="$dst.bundle" --output="$dst.co"
    "$objdump" --mcpu=gfx938 -d "$dst.co" > "$dst.asm"
    sha256sum "$dst.co"
done
