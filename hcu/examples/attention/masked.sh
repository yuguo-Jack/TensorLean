#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/../..
export HIP_VISIBLE_DEVICES=-1
mode=${1:-linear}
gap=${2:-0}
flags=()
case "$mode" in
    planar) flags+=(-DPLANAR) ;;
    linear) ;;
    *) exit 2 ;;
esac
case "$gap" in 0|1|4) ;; *) exit 2 ;; esac
d=hygon_tmp/mask-scale-$mode-$gap
mkdir -p "$d/tmp"
export TMPDIR="$PWD/$d/tmp"
hipcc --offload-arch=gfx938 -std=c++17 -O3 -DGAP="$gap" "${flags[@]}" examples/attention/masked.hip -o "$d/probe"
/opt/dtk/aillvm/bin/llvm-objcopy --dump-section ".hip_fatbin=$d/obj.bundle" "$d/probe" "$d/inspect"
clang-offload-bundler --type=o --unbundle --targets=hipv4-amdgcn-amd-amdhsa--gfx938 \
    --input="$d/obj.bundle" --output="$d/probe.co"
/opt/dtk/aillvm/bin/llvm-objdump --mcpu=gfx938 -d "$d/probe.co" > "$d/probe.asm"
grep -e v_pk_fma -e v_mul_f32 -e v_exp_f32 "$d/probe.asm"
sha256sum "$d/probe.co"
