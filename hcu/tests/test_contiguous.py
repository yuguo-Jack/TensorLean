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

    def test_tail(self):
        self.assertEqual(len(set(contiguous.TAIL_EDITS)), 28)
        check_lean("""import Hcu.Check.Interior
open Hcu.Contiguous.Interior
theorem result :
    (owner 255 255,source 255 255) = (511,127) ∧ pc 127 = 2631 ∧
    (idx 0 64,col 0 64) = (16,0) ∧
    location 0 0 0 0 256 511 127 = 131070 ∧
    location 0 0 0 1 256 0 0 = 131072 ∧
    location 4096 8 1 1 512 0 0 = 266768 ∧
    pack 0x3f808000 false = 0x3f80 ∧ pack 0x3f818000 false = 0x3f82 ∧
    pack 0x7fc10001 true = 0x7fff ∧ check #[] = false := by decide +kernel
#print axioms result
""")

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
