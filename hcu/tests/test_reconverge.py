import unittest

from hcu_verify import Unsupported, reconverge
from hcu_verify.pipeline import check_lean


class Reconverge(unittest.TestCase):
    def test_partial_masks_across_loop_and_alternate_arm(self):
        lines = [
            "s_and_saveexec_b64 s[4:5], vcc // 0: BE84206A",
            "s_xor_b64 s[4:5], exec, s[4:5] // 4: 8884047E",
            "s_or_saveexec_b64 s[4:5], s[4:5] // 8: BE842104",
            "s_xor_b64 exec, exec, s[4:5] // C: 88FE047E",
            "s_nop 0 // 10: BF800000",
            "s_or_b64 exec, exec, s[4:5] // 14: 87FE047E",
            "s_barrier // 18: BF8A0000",
            "s_cbranch_scc1 65528 // 1C: BF85FFF8",
            "s_endpgm // 20: BF810000",
        ]
        source, stats = reconverge.certificate(lines, "masks", "code")
        self.assertEqual((stats["saved"], stats["cover"], stats["edits"]), (1, 3, 5))
        words = [int(s.split()[-1], 16) for s in lines]
        check_lean(f"""import Hcu.Check.Reconverge
open Hcu.Attention
open Hcu.Attention.Reconverge
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
def code : Raw.Code := #{words}
{chr(10).join(source)}
theorem result : FullWave code ∧ masksReject = true ∧
    accepts (code.set! 4 0xbf840001) masks = false ∧
    accepts (code.set! 4 0xbe850080) masks = false ∧
    accepts (code.set! 4 0xbe860080) masks = true ∧
    accepts (code.set! 4 0xbefe0080) masks = false ∧
    accepts (code.set! 4 0x7da80000) masks = false ∧
    accepts (code.set! 4 0xffd40008) masks = false ∧
    accepts code (masks.set! 6 .free) = false ∧
    accepts code (masks.set! 2 (.cover 6)) = false := by
  exact ⟨certify (l := masks) (by decide +kernel),by decide +kernel⟩
#print axioms result
""")
        # An alternative route from pc 4 to pc 6 requires EXEC already
        # full at pc 4, incompatible with the fall-through demand.
        lines[4] = "s_cbranch_scc0 1 // 10: BF840001"
        with self.assertRaisesRegex(Unsupported, "EXEC"):
            reconverge.certificate(lines, "masks", "code")

    def test_wrong_pair_rejected(self):
        for r in (3, 6, 104):
            lines = [
                f"s_and_saveexec_b64 s[{r}:{r+1}], vcc // 0: BE84206A",
                "s_or_b64 exec, exec, s[4:5] // 4: 87FE047E",
                "s_barrier // 8: BF8A0000",
                "s_endpgm // C: BF810000",
            ]
            with self.assertRaisesRegex(Unsupported, "EXEC"):
                reconverge.certificate(lines, "masks", "code")
