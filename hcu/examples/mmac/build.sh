#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/../..
export HIP_VISIBLE_DEVICES=-1
precision="${1:-bf16}"
flags=()
out="hygon_tmp/mmac"
case "$precision" in
    bf16) ;;
    f16) flags=(-DTEST_F16); out="hygon_tmp/mmac-f16" ;;
    *) echo "expected bf16 or f16" >&2; exit 2 ;;
esac
mkdir -p "$out/tmp"
export TMPDIR="$PWD/$out/tmp"
hipcc -std=c++17 --offload-arch=gfx938 examples/mmac/run.cpp -o "$out/probe"
hipcc "${flags[@]}" --genco --offload-arch=gfx938 -O3 examples/mmac/basis.hip -o "$out/basis.bundle"
clang-offload-bundler --type=o --unbundle --targets=hipv4-amdgcn-amd-amdhsa--gfx938 \
    --input="$out/basis.bundle" --output="$out/basis.co"
"${OBJDUMP:-/opt/dtk/aillvm/bin/llvm-objdump}" --mcpu=gfx938 -d "$out/basis.co" > "$out/basis.asm"
python3 examples/mmac/check_spacing.py "$out/basis.asm" "$precision"
sha256sum "$out/basis.co"
