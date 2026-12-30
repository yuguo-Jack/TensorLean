#!/usr/bin/env bash
# After a fresh host-side idle check run one batch on one designated card.
set -euo pipefail
cd "$(dirname "$0")"/../..
cd "${2:-hygon_tmp/masked}"
case "${1:-}" in base|holdout|persistent|spill) ;; *) echo "expected base, holdout, persistent or spill" >&2; exit 2 ;; esac
[[ "${HIP_VISIBLE_DEVICES:?select one checked idle device}" =~ ^[0-9]+$ ]]
echo "608cf22bf1080cc17ed832f3add56f4a85a3a53ea00e0ea6b83f4e41f7192c8a  kernel.co" | sha256sum -c -
entry=_ZN8deepgemm53grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch60grouped_bf16_gemm_nt_masked_bm64_bn256_bk128_prefetch_kernelEPK14__hip_bfloat16S3_PS1_PKiiiiiiii
set -C
{ sha256sum kernel.co probe; ./probe kernel.co "$entry" "$1"; } > "$1.txt"
cat "$1.txt"
