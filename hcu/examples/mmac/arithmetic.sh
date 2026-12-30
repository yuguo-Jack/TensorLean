#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/../..
export HIP_VISIBLE_DEVICES=-1
d=hygon_tmp/arith
mkdir -p "$d/tmp"
export TMPDIR="$PWD/$d/tmp"
hipcc --offload-arch=gfx938 -std=c++17 -O3 examples/mmac/arithmetic.cpp -o "$d/probe"
/opt/dtk/aillvm/bin/llvm-objcopy --dump-section ".hip_fatbin=$d/obj.bundle" "$d/probe" "$d/inspect"
clang-offload-bundler --type=o --unbundle --targets=hipv4-amdgcn-amd-amdhsa--gfx938 \
    --input="$d/obj.bundle" --output="$d/probe.co"
/opt/dtk/aillvm/bin/llvm-objdump --mcpu=gfx938 -d "$d/probe.co" > "$d/probe.asm"
grep -B3 -A1 v_mmac "$d/probe.asm"
sha256sum "$d/probe.co"
