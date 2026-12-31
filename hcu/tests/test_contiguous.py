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
#print axioms _root_.result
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
#print axioms _root_.result
""")

    def test_feed(self):
        self.assertEqual(len(set(contiguous.FEED_EDITS)), 46)
        check_lean("""import Hcu.Check.Feed
open Hcu.Contiguous Hcu.Contiguous.Feed
theorem result :
    la 15 8 = 47 ∧ origin 47 1 0 = 58 ∧
    ds 47 1 0 = 3072 ∧ packet 3 0 58 = 3072 ∧
    ds 45 1 1 = packet 1 0 62 ∧
    ds 15 1 0 = 4064 ∧
    dsPC 1 1 1 15 = 1349 ∧ macPC 1 1 1 63 = 1421 ∧
    bSlot 127 63 = 3 ∧
    addresses 4096 8192 256 257 512 511 127 127 =
      (4096+2*(256*255+127),8192+2*(257*255+127)) ∧
    operands 0 0 4 = (0,8,0,8) ∧ operands 0 0 16 = (0,4,0,4) ∧
    operands 511 127 128 = (255,128,255,128) ∧
    projection #[] 0 = false ∧
    (ALU.run #[0x2601ecbf] 765 [(0,1)]).isSome := by
  decide +kernel
#print axioms _root_.result
""")

    def test_affine(self):
        check_lean("""import Hcu.Check.Feed
open Hcu.Contiguous Hcu.Contiguous.ALU Hcu.Attention.Raw
def ops : Code := #[0x2601ecbf,0x8e448124,two 0xd285000a 0x20044]
def exampleRun (t : Nat) := (run ops t [(0,3)]).bind fun f => f[266]!
theorem result : exampleRun 767 = some (Expr.mk 0 63 0 0) ∧
    exampleRun 512 = some (val 0) ∧
    run ops 767 [(2,3)] = none ∧
    run ops 767 [(0,4)] = none := by decide +kernel
#print axioms _root_.result
""")

    def test_grid(self):
        self.assertEqual(len(set(contiguous.GRID_EDITS)), 29)
        check_lean("""import Hcu.Check.Dispatch
open Hcu.Contiguous.Dispatch
-- m is the number of 256-row tiles. With 11 tiles, the last
-- 48 workgroups are split across 16 columns and 3 rows.
theorem result :
    (x 11 127, y 11 127) = (15,7) ∧ (x 11 128,y 11 128) = (0,8) ∧
    (x 11 131,y 11 131) = (1,8) ∧ (x 11 175,y 11 175) = (15,10) ∧
    block 11 10 15 = 175 ∧ writer 11 2815 4095 = (175,511,127) ∧
    select 11 131 0 = (1,8) ∧ select 11 131 1 = (1,8) ∧
    select 11 131 2 ≠ (1,8) ∧
    addr 0 4096 11 175 511 127 = 2*(2816*4096-1) ∧
    guards #[] = false := by decide +kernel
#print axioms _root_.result
""")
