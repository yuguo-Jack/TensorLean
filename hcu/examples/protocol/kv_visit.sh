#!/usr/bin/env bash
# Build only. Probe execution requires an idle, explicitly selected gfx938.
set -euo pipefail
cd "$(dirname "$0")"/../..
export HIP_VISIBLE_DEVICES=-1
mkdir -p hygon_tmp/kv_visit/tmp
cd hygon_tmp/kv_visit
export TMPDIR="$PWD/tmp"
hipcc -std=c++17 -O3 --offload-arch=gfx938 ../../examples/protocol/kv_visit.hip -o probe
/opt/dtk/aillvm/bin/llvm-objcopy --dump-section .hip_fatbin=hip.bundle probe saved
clang-offload-bundler --type=o --unbundle --targets=hipv4-amdgcn-amd-amdhsa--gfx938 \
    --input=hip.bundle --output=hip.co
/opt/dtk/aillvm/bin/llvm-objdump --mcpu=gfx938 -d hip.co > hip.asm
sha256sum probe hip.co hip.asm
grep -B2 -A18 'v_writelane' hip.asm
grep -nE 's_waitcnt|global_store_dword' hip.asm
# One audit word, then 16 pairs of stores. Reject a different build
# if a counter wait was added between any two of the data stores.
awk '/global_store_dword/ {n++} /s_waitcnt/ && n>=2 && n<33 {bad=1}
     END {exit (bad || n!=33)}' hip.asm
