import copy
import json
import unittest

from examples.attention import exchange
from hcu_verify import Unsupported, main_isa as isa
from hcu_verify.pipeline import check_lean


class MainTests(unittest.TestCase):
    def test_shapes(self):
        raw = isa.archive()
        data = json.loads(isa.DATA.with_name("attention.json").read_bytes())
        _, stats = isa.proof(raw, data)
        self.assertEqual(
            stats,
            dict(
                chains=412,
                events=1888,
                mmac=1856,
                branches=697,
                instructions=23016,
                gradient=288,
                probability=304,
            ),
        )
        bad = copy.deepcopy(raw)
        first = next(iter(bad.values()))
        first["chains"][0][1][0][1] = "--"
        with self.assertRaises(Unsupported):
            isa.proof(bad, data)
        first["chains"] = first["chains"][1:]
        with self.assertRaises(Unsupported):
            isa.proof(bad, data)

    def test_counter_and_accumulator(self):
        check_lean("""import Hcu.Check.Attention
open Hcu.Attention
def u : Step := ⟨15,20,4,8,0,1,1,4,8,10,2,2⟩
def v : Step := ⟨16,20,6,10,20,1,1,4,8,10,2,2⟩
theorem result :
    linked 0 0 [u,v] = true ∧ paired [u,v] = true ∧
    linked 0 0 [u,{ v with c := 21 }] = false ∧
    paired [u,{ v with readPC := 5 }] = false ∧
    paired [u,{ v with b := 8 }] = false ∧
    linked 0 0 [{ u with limit := 3 },v] = false ∧
    linked 0 0 [{ u with waitPC := 15 },v] = false := by decide +kernel
#print axioms result
""")

    def test_branch_bypass_wait(self):
        code = [
            "global_load_dwordx4 v[1:4], v[5:6], off // 0: 00000000 00000000",
            "s_cbranch_scc0 1 // 8: BF840001",
            "s_waitcnt vmcnt(0) // C: BF8C0F70",
            "s_endpgm // 10: BF810000",
        ]
        parents = isa.edges(code)
        self.assertEqual(isa.writers(3, 1, parents, list(map(isa.instr, code))), {0})
        self.assertFalse(isa.vm_ready(3, 1, parents, list(map(isa.instr, code)), code))
        code[1] = "s_nop 0 // 8: BF800000"
        self.assertTrue(
            isa.vm_ready(3, 1, isa.edges(code), list(map(isa.instr, code)), code)
        )

    def test_nonlinear_mutations(self):
        path = next(
            row for v in isa.archive().values() for row in v["flows"] if row[16]
        )
        data = "⟨" + ",".join(map(str, path)) + "⟩"
        check_lean(
            """import Hcu.Check.Flow
open Hcu.Attention
def f : Flow := """
            + data
            + """
theorem result : f.ok = true ∧
    ({f with arg := f.z+1} : Flow).ok = false ∧
    ({f with src := f.gradient+1} : Flow).ok = false ∧
    ({f with sub := f.mul} : Flow).ok = false ∧
    ({f with diff := f.p} : Flow).ok = false ∧
    covers [f] f.pack f.dst = false := by decide +kernel
#print axioms result
"""
        )

    def test_private_word_checks(self):
        check_lean("""import Hcu.Check.Raw
open Hcu.Attention Hcu.Attention.Raw
def u : Step := ⟨3,20,4,8,0,0,0,1,8,2,0,0⟩
def code : Code := #[0xbf800000,two 0xd9fe0000 0x08000007,0xbf8cc07f,
    two 0xffd40014 (triplet 4 8 0),0xbf810000]
theorem result :
    boundaries code = true ∧ checkStep code true false u = true ∧
    boundaries (code.set! 0 0xbf820001) = false ∧
    checkStep code false false u = false ∧
    checkStep code true true u = false ∧
    checkStep code true false {u with a := 6} = false ∧
    checkStep (code.set! 2 0xbf8cc17f) true false u = false ∧
    allSites code [] = false := by decide +kernel
#print axioms result
""")

    def test_silent_rank_and_outcomes(self):
        from hcu_verify.synchrony import classify

        self.assertEqual(
            classify(["cond", "pass", "s_barrier", "s_endpgm"], [[1, 2], [2], [3], []]),
            [(3, 2), (3, 1), (3, 0), (0, 0)],
        )
        with self.assertRaises(ValueError):
            classify(["back"], [[0]])
        check_lean("""import Hcu.Check.Synchrony
open Hcu.Attention.Sync
def g : Graph := #[.edge 1 2,.edge 2 2,.barrier 3,.halt]
def l : Labels := #[(3,2),(3,1),(3,0),(0,0)]
theorem result :
    Agreement g l ∧
    ok (g.set! 0 (.edge 1 3)) l = false ∧
    ok (g.set! 1 (.edge 1 1)) l = false ∧
    ok (g.set! 1 (.edge 2 5)) l = false ∧
    ok g (l.set! 1 (3,2)) = false ∧
    ok (g.set! 0 (.edge 1 3)) (l.set! 0 (1,0)) = true := by
  exact ⟨agreement (valid (by decide +kernel)), by decide +kernel⟩
#print axioms result
""")

    def test_exchange(self):
        evidence = exchange.archived()["evidence"]
        evidence["matrix"] = "bad"
        with self.assertRaises(ValueError):
            exchange.check(evidence)
        self.assertEqual(exchange.halfword(1, 0, 4), 9)
        self.assertEqual(exchange.halfword(64, 63, 7), 1023)
