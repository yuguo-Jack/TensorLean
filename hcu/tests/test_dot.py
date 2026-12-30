"""A synthetic live-register pattern, independent of the proprietary package."""

import unittest

from hcu_verify import Unsupported
from hcu_verify.dot import tails


def example():
    ops = [
        "s_load_dword s33, s[4:5], 0x1c4",
        "v_mbcnt_lo_u32_b32 v1, -1, 0",
        "v_mbcnt_hi_u32_b32 v1, -1, v1",
        "v_and_b32_e32 v0, 7, v0",
        "v_cmp_eq_u32_e32 vcc, 0, v0",
    ]
    for m in (4, 2, 1):
        ops.extend(
            [
                f"v_xor_b32_e32 v{m + 2}, {m}, v1",
                f"v_lshlrev_b32_e32 v{m + 2}, 2, v{m + 2}",
            ]
        )
    for r in range(4):
        for m in (4, 2, 1):
            ops.append(f"ds_bpermute_b32 v9, v{m + 2}, v8")
            if m == 1:
                ops.extend(["s_and_saveexec_b64 s[0:1], vcc", "s_cbranch_execz 5"])
            ops.extend(["s_waitcnt lgkmcnt(0)", "v_add_f32_e32 v8, v8, v9"])
        ops.extend(
            [
                "v_mul_f32_e32 v8, s33, v8",
                f"global_store_dword v0, v8, s[4:5] offset:{128 * r}",
            ]
        )
        if r != 3:
            ops.append("s_or_b64 exec, exec, s[0:1]")
    return ops + ["s_endpgm"]


class Dot(unittest.TestCase):
    def test_projection(self):
        ops = example()
        self.assertEqual([r["offset"] for r in tails(ops)], [0, 128, 256, 384])
        for src, dst in [
            ("v6, 4, v1", "v6, 8, v1"),
            ("lgkmcnt(0)", "vmcnt(0)"),
            ("v0, 7, v0", "v0, 3, v0"),
            ("v8, v8, v9", "v8, v8, v7"),
            ("offset:384", "offset:512"),
            ("s33, v8", "s34, v8"),
        ]:
            with self.subTest(src=src), self.assertRaises((Unsupported, ValueError)):
                tails([line.replace(src, dst) for line in ops])
