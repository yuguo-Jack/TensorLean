"""Generated contractions avoid shipping any installed Attention binary."""

import unittest

from hcu_verify import Unsupported
from hcu_verify.dot_local import local_products
from hcu_verify.pipeline import check_lean


def inputs(width, dtype):
    ops, roots = [], []
    for start in range(0, 4 * width, 4):
        ops += [
            f"global_load_dwordx4 v[{start}:{start + 3}], v[192:193], off",
            "s_waitcnt vmcnt(0)",
        ]
    for row in range(4):
        for i in range(width):
            for bank, dest in [(0, 128), (1, 129)]:
                reg = ((bank * 4 + row) * width + i) // 2
                if dtype == "bf16":
                    convert = "v_and_b32_e32" if i % 2 else "v_lshlrev_b32_e32"
                    mask = "0xffff0000" if i % 2 else "16"
                    ops.append(f"{convert} v{dest}, {mask}, v{reg}")
                elif i % 2:
                    ops.append(
                        f"v_cvt_f32_f16_sdwa v{dest}, v{reg} dst_sel:DWORD dst_unused:UNUSED_PAD src0_sel:WORD_1"
                    )
                else:
                    ops.append(f"v_cvt_f32_f16_e32 v{dest}, v{reg}")
            op = "v_fmac_f32_e32" if i else "v_mul_f32_e32"
            ops.append(f"{op} v130, v129, v128")
        roots.append(len(ops))
        ops.append("ds_bpermute_b32 v131, v135, v130")
    return ops, set(roots)


class Local(unittest.TestCase):
    def test_paired(self):
        for width, dtype in [(8, "fp16"), (8, "bf16"), (16, "bf16")]:
            ops, roots = inputs(width, dtype)
            trees = []
            projection = local_products(ops, roots, trees=trees)
            self.assertEqual(len(trees), 4)
            for row, (root, tr) in enumerate(zip(sorted(roots), trees, strict=True)):
                for i in range(width - 1, -1, -1):
                    self.assertEqual(tr[:4], ("fma" if i else "mul", root - 1 - 3*(width-1-i),
                                              row*width+i, (row+4)*width+i))
                    if i:
                        tr = tr[4]
            self.assertEqual(projection["dtype"], dtype)
            self.assertEqual(projection["width"], width)
            self.assertEqual(
                sorted(projection["products"][3]),
                [[3 * width + i, 7 * width + i] for i in range(width)],
            )
            idx = 2 * width
            for position, replacement in [
                (1, "s_waitcnt vmcnt(1)"),
                (idx, ops[idx].replace(", v0", ", v1")),
                (idx + 2, "v_mul_f32_e32 v130, v128, v128"),
                (idx + 3, ops[idx]),
                (idx + 5, "v_mul_f32_e32 v130, v129, v128"),
            ]:
                with (
                    self.subTest(width=width, dtype=dtype, pc=position),
                    self.assertRaises(Unsupported),
                ):
                    local_products(
                        ops[:position] + [replacement] + ops[position + 1 :], roots
                    )

    def test_lean_rejects_swapped_source(self):
        check_lean("""import Hcu.Check.Butterfly
open Hcu.Butterfly
theorem result : Valid (8,1,(expected 8 1).reverse) ∧
    ¬ Valid (8,1,(expected 8 1).set 3 (11,44)) ∧
    ¬ Valid (16,2,(expected 16 2).set 3 (34,98)) ∧
    ¬ Valid (8,4,expected 8 4) := by decide +kernel
#print axioms result
""")
