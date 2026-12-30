import unittest

from hcu_verify import Unsupported
from hcu_verify.layout import INDICES, cases, check, archived
from hcu_verify.pipeline import check_lean


class Layout(unittest.TestCase):
    def test_archive(self):
        result, symbols = archived()
        self.assertTrue(result["wide_indices"])
        self.assertEqual(list(map(len, symbols)), [411, 499, 483])
        rows = [line.encode() for line, _, _ in cases()]
        with self.assertRaises(Unsupported):
            check(b"\n".join(rows), require_offsets=True)
        with self.assertRaises(Unsupported):
            check(b"\n".join([INDICES.replace(b"4294967296", b"0")] + rows))
        self.assertEqual(result, check(b"\n".join([INDICES] + rows) + b"\n"))

    def test_raw_layout_rejections(self):
        check_lean("""import Hcu.Check.LayoutISA
open Hcu.Layout.ISA
def raw : Array Nat := #[0xbf880002,0xdc708000,0x7f0200,0xbf810000]
theorem result :
    Verified raw 0 ∧
    check (raw.set! 0 0xbf88ffff) 0 = false ∧
    check (raw.set! 0 0xbf880001) 0 = false ∧
    check (raw.set! 1 0xdc7c8000) 0 = false ∧
    check (raw.set! 1 0xdc708002) 0 = false ∧
    check (raw.set! 3 0xc0020002) 0 = false := by
  exact ⟨certify (by decide +kernel), by decide +kernel⟩
#print axioms result
""")

    def test_grid(self):
        rows = [line.encode() for line, _, _ in cases()]
        self.assertEqual(len(set(rows)), 189)
        result = check(b"\n".join(rows))
        self.assertEqual(result["by_input_domain"]["transpose_pre"], 63)
        self.assertEqual(result["by_input_domain"]["pack_pre"], 27)
        self.assertEqual(result["by_input_domain"]["transpose_pack_pre"], 39)
        for bad in [
            rows[1:],
            rows[::-1],
            rows + rows[-1:],
            [rows[1]] + rows[1:],
            [rows[0].replace(b"ok", b"bad")] + rows[1:],
        ]:
            with self.assertRaises(Unsupported):
                check(b"\n".join(bad))
