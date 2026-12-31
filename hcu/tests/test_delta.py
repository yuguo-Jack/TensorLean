import json
from pathlib import Path
import unittest

from hcu_verify.delta import KEY, WIDE, translate
from hcu_verify.pipeline import check_lean


class DeltaTests(unittest.TestCase):
    def test_projection(self):
        def op(line):
            return translate(line, 0, [0x1000], {0x100c: 2})

        self.assertEqual(op("s_cbranch_scc0 2"), ("bz", 2))
        self.assertEqual(op("v_addc_co_u32_e32 v7, vcc, 0, v2, vcc"),
                         ("high", 263, 512, 258, 106))
        self.assertEqual(op("global_store_dword v0, v5, s[4:5] offset:128"),
                         ("write", 256, 4, 128, 261))
        self.assertEqual(op("v_mad_u64_u32 v[1:2], s[8:9], s18, v33, 0"),
                         ("mad", 257, 18, 289, 512, 8))
        with self.assertRaises(ValueError):
            op("s_unknown s0, s1")

    def test_dense_fragments_and_boundary(self):
        fixture = json.loads(Path(__file__).with_name("attention.json").read_bytes())
        self.assertEqual(fixture["calls"][0][1], KEY)
        rec = fixture["dots"][KEY]
        terms = [[tuple(pair) for pair in row] for row in rec["local"]["products"]]
        stores = [r["store"] for r in rec["reductions"]]
        loads = rec["local"]["loads"]
        check_lean(f"""import Hcu.Check.Delta
open Hcu.Attention.Delta
def ps : Pairs := fun j => ({terms} : List (List (Nat × Nat)))[j]?.getD []
def base := put2 (Array.replicate 512 .lost) 4 (.lo 1 0) (.hi 1 0)
def add := plus base 0 254 (.lo 1 0) (.num 32752)
def upper (x : Word) := add.bind (fun f => (plusHigh f 1 254 x (.num 0)).map (get · 1))
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
theorem result :
    paired ps = true ∧ (List.range 8).map loadPC = {loads} ∧
    (List.range 4).map storePC = {stores} ∧
    (upper (.hi 1 0) == some (.hi 1 32752)) = true ∧ (upper (.hi 0 0)).isNone = true ∧
    (upper (.hi 1 16)).isNone = true ∧
    input 1 255 3 + 16 = 32768 ∧ output 1 248 3 + 4 = 1024 ∧
    (events 1 248).length = 12 ∧ (events 1 255).length = 8 ∧
    accepted #[] = false := by decide +kernel
#print axioms result
""")

    def test_causal_boundary(self):
        fixture = json.loads(Path(__file__).with_name("attention.json").read_bytes())
        self.assertEqual(fixture["calls"][1][1], WIDE)
        rec = fixture["dots"][WIDE]
        terms = [[tuple(pair) for pair in row] for row in rec["local"]["products"]]
        stores = [r["store"] for r in rec["reductions"]]
        loads = rec["local"]["loads"]
        check_lean(f"""import Hcu.Check.Wide
open Hcu.Attention Hcu.Attention.Wide
def ps : Delta.Pairs := fun j => ({terms} : List (List (Nat × Nat)))[j]?.getD []
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem result :
    paired ps = true ∧ (List.range 16).map loadPC = {loads} ∧
    (List.range 4).map storePC = {stores} ∧
    events 1 1 7 = [(197,0,65904),(211,0,66032),(415,1,65904),(429,1,66032)] ∧
    events 1 1 8 = [(731,2,1540),(764,2,1668),(797,2,1796),(830,2,1924)] ∧
    events 1 1 9 = [] ∧ (events 1 1 248).getLast? = some (830,2,2044) ∧
    accepted #[] = false := by decide +kernel
#print axioms result
""")
        self.assertEqual(translate("global_load_dwordx4 v[1:4], v[1:2], off offset:128", 0, [], {}),
                         ("read", 257, 257, 128))
        self.assertEqual(translate("v_addc_co_u32_e64 v2, s[6:7], 0, v1, s[6:7]", 0, [], {}),
                         ("high", 258, 512, 257, 6))
