#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/../..
export HIP_VISIBLE_DEVICES=-1
mkdir -p hygon_tmp/gather/tmp
cd hygon_tmp/gather
export TMPDIR="$PWD/tmp"
hipcc -O3 -std=c++17 --offload-arch=gfx938 ../../examples/attention/gather.hip -o probe
/opt/dtk/aillvm/bin/llvm-objcopy --dump-section .hip_fatbin=hip.bundle probe saved
clang-offload-bundler --type=o --unbundle --targets=hipv4-amdgcn-amd-amdhsa--gfx938 \
    --input=hip.bundle --output=hip.co
/opt/dtk/aillvm/bin/llvm-objdump --mcpu=gfx938 -d hip.co > hip.asm
sha256sum probe hip.co hip.asm
grep -E 'saveexec|ds_bpermute|ds_read_m|ds_write|waitcnt|s_mov_b64 exec' hip.asm
