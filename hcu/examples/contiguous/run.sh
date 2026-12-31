#!/usr/bin/env bash
# Use a fresh working directory. No automatic card selection.
set -euo pipefail
src=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
image=DeepGemm_W16A16_BF16_PERCHANNEL_ASM_TN_MT256X256X64_BF16.co
case "${1:-}" in
  prepare)
    python "$src/dispatch_probe.py" fetch
    mkdir -p tmp
    export TMPDIR="$PWD/tmp"
    hipcc --offload-arch=gfx938 -O2 -std=c++17 "$src/group_probe.cpp" -o group_probe
    python "$src/dispatch_probe.py" build
    ;;
  direct|dispatch|scales)
    [[ "${HIP_VISIBLE_DEVICES:-}" =~ ^[0-9]+$ ]] || {
      echo 'First verify an idle gfx938 and select just that device' >&2
      exit 2
    }
    if [[ "$1" == direct ]]; then
      echo "dd8aba6f6d81802fc850e24e541b44d76dafaf9f35c44d7bed7d8b158b7875d9  $image" | sha256sum -c - >&2
      ./group_probe "$image" | tee direct.txt
      test "$(wc -l < direct.txt)" -eq 7
    elif [[ "$1" == scales ]]; then
      python "$src/scale_probe.py" | tee scales.json
      python -m json.tool scales.json > /dev/null
    else
      python "$src/dispatch_probe.py" run | tee dispatch.json
      python -m json.tool dispatch.json > /dev/null
    fi
    ;;
  *) echo 'usage: run.sh prepare|direct|dispatch|scales' >&2; exit 2 ;;
esac
