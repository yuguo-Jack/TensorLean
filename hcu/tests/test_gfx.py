"""The trusted checker must not accept decoder holes as instructions."""
import unittest

from hcu_verify.pipeline import check_lean


class GfxTests(unittest.TestCase):
    def test_decoder(self):
        check_lean("""import Hcu.Gfx.Decode
open Hcu.Gfx
theorem result :
    stream 1 [0xc00a0602,32] = true ∧
    stream 2 [0xc00a0602,32] = false ∧
    stream 1 [0xc00a0602] = false ∧
    stream 1 [0xbebc00ff] = false ∧
    stream 1 [0xffffffff] = false ∧
    stream 1 [0xffd4003d,0x04f683b1] = true ∧
    stream 1 [0xffd4003d,0x04f283b1] = false ∧
    target 10 65525 = some 0 ∧ target 10 65524 = none ∧
    (parse #[0xbf820001,0xc00a0602,32,0xbf810000]).toOption.isNone = true ∧
    (parse #[0xbf820002,0xc00a0602,32,0xbf810000]).toOption.isSome = true := by
  decide +kernel
#print axioms result
""")
