import unittest

from hcu_verify import Unsupported, contiguous
from hcu_verify.pipeline import check_lean


class FullTile(unittest.TestCase):
    def test_import(self):
        with self.assertRaises(Unsupported):
            contiguous.split(b"not the reviewed image")
        widths = bytes.fromhex((contiguous.machine.ROOT / "tests/contiguous.widths").read_text())
        self.assertEqual(len(widths)*8, 11400)
        self.assertEqual(sum(byte.bit_count() for byte in widths), 7634)
        self.assertEqual(contiguous.sha256(widths).hexdigest(), contiguous.WIDTHS)
        self.assertEqual(len(set(pc for pc, _ in contiguous.EDITS)), 22)
        self.assertTrue(all(0 <= pc < 2634 and mask for pc, mask in contiguous.EDITS))

    def test_roles(self):
        check_lean("""import Hcu.Check.Contiguous
open Hcu.Contiguous
theorem result :
    (expected 8 2).barriers = #[497,512,497,512,516] ∧
    (expected 7 2).barriers = #[689,691,1082,1175,1263,1356,1446,1496,1504,1538] ∧
    (expected 3 3).barriers = #[689,691,785,878,966,1059,785,878,1446,1496,1504,1538] ∧
    (expected 0 64).macs = 8192 ∧ (expected 11 64).feeds = 512 ∧
    mac 0 ≠ mac 128 ∧ mac 0 = mac 256 ∧
    layout #[1,4294967296,3] = #[0,1,3,4] ∧
    accepted #[] 1 = false ∧ (play #[] 4 1).toOption = none := by
  decide +kernel
#print axioms result
""")
