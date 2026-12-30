# Fixture from HYGON-AI/deepgemm-das

Copyright (c) 2026 Hygon Information Technology Co., Ltd.
Copyright (c) 2025 DeepSeek

The machine code and disassembly in this directory derive from the
[public source at 36a6ce4](https://github.com/HYGON-AI/deepgemm-das/blob/36a6ce44f6f6738c853e6e56ae12300fef2f46ea/csrc/arch/gfx936_gfx938_shared/m_grouped_bf16_gemm_nt_masked/bm64_bn256_bk128_prefetch.inc.cuh).
See the [MIT license](LICENSE) and [upstream notices](https://github.com/HYGON-AI/deepgemm-das/blob/36a6ce44f6f6738c853e6e56ae12300fef2f46ea/THIRD_PARTY_NOTICES.md).

[prepare.py](../../examples/masked/prepare.py) omits the host headers and launch wrappers and closes the namespace.
[build.sh](../../examples/masked/build.sh) compiles the unchanged device body with DCC 26.04 for gfx938.
The three logs record direct module observations on the original executable.
The archived hex image is for static analysis only. Only the 145 bytes of non-allocated
`.comment` at file offset 12304 are zeroed to omit compiler-internal build information.
The hashes for the original image and archive are separate. Verify the exact transform with
`python tools/deepgemm.py compare --inputs hygon_tmp/masked` from the hcu directory.
No GPU is used by that command or by `python tools/deepgemm.py offline`.

The same license and origin apply to `extension.hex` and `small.asm`.
The [dispatcher](https://github.com/HYGON-AI/deepgemm-das/blob/36a6ce44f6f6738c853e6e56ae12300fef2f46ea/csrc/arch/gfx936_gfx938_shared/m_grouped_bf16_gemm_nt_masked/dispatch.inc.cuh)
also includes the adjacent `bm64_bn256_bk128_small_m.inc.cuh`.
[extension.sh](../../examples/masked/extension.sh) maps two CUDA includes to HIP and
adds a pybind wrapper. Its bundled gfx938 ELF has the same redaction at offset 23568.
`launches.json` records the four observed kernel names in order and driver results,
omitting profiler process IDs, absolute timestamps and unrelated events.

`rounds.json` records the common raw little-endian BF16 rows for the two
forced modes in [the cancellation experiment](../../examples/masked/round_probe.py).
The probe checks all rows against these representatives, plus guards, masked
zeros, preserved rows, and read-only inputs. The fixture contains no profiler
IDs or device addresses. Run `python -m hcu_verify.round_bounds` from hcu.
