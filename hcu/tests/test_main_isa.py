import copy
import json
import unittest

from examples.attention import exchange
from hcu_verify import Unsupported, main_isa as isa
from hcu_verify.pipeline import check_lean


class MainTests(unittest.TestCase):
    def test_abi_evidence(self):
        from hcu_verify.attention_archive import DATA, launches
        calls = json.loads(DATA.read_bytes())["calls"]
        dense = json.loads(DATA.with_name("attention_launch.json").read_bytes())
        wide = json.loads(DATA.with_name("attention_causal_launch.json").read_bytes())
        self.assertTrue(launches(calls, dense, wide, require_gain=True)["gain_words_observed"])
        previous = {k: v for k, v in wide.items() if k != "gain_words"}
        self.assertFalse(launches(calls, dense, previous)["gain_words_observed"])
        with self.assertRaises(Unsupported):
            launches(calls, dense, previous, require_gain=True)
        for i in range(4):
            bad = copy.deepcopy(wide)
            bad["gain_words"][i] = wide["gain_words"][(i+2) % 4]
            with self.assertRaises(Unsupported):
                launches(calls, dense, bad)
        old = {k: v for k, v in wide.items() if k not in ("normalization", "stat_inputs", "gain_words")}
        self.assertFalse(launches(calls, dense, old)["statistic_inputs_observed"])
        with self.assertRaises(Unsupported):
            launches(calls, dense, old, require_statistics=True)
        sample = dict(old, normalization=3, stat_inputs=0x3fff)
        self.assertTrue(launches(calls, dense, sample, require_statistics=True)["statistic_inputs_observed"])
        for key in ("normalization", "stat_inputs"):
            partial = sample.copy()
            del partial[key]
            with self.assertRaises(Unsupported):
                launches(calls, dense, partial)
            for bit in range(sample[key].bit_length()):
                with self.assertRaises(Unsupported):
                    launches(calls, dense, {**sample, key: sample[key] ^ (1 << bit)})
        for key, value in [("flags", 0xffe), ("lse", 0xeff), ("lse", 0xff7),
                           ("forward", 0xfe), ("outputs", 0x7fff), ("window", 9), ("sequence", 15),
                           ("grid", [1, 1, 2]), ("lengths", [128, 129]),
                           ("block", [128, 1, 1]), ("key", calls[0][1])]:
            with self.assertRaises(Unsupported):
                launches(calls, dense, {**wide, key: value})
        dense[calls[0][3]]["inputs"][4] ^= 8
        with self.assertRaises(Unsupported):
            launches(calls, dense, wide)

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

    def test_dense_entry_and_universal_control(self):
        from hcu_verify import dense

        fixture = json.loads(isa.DATA.with_name("attention.json").read_bytes())
        _, stats = dense.source(fixture)
        self.assertEqual(
            [(x["mmac"], len(x["barriers"]), x["free"]) for x in stats.values()],
            [(64, 17, 10), (256, 32, 0), (192, 25, 0)],
        )
        dk = list(stats.values())[1]
        self.assertEqual(dk["groups"], [0, 1])
        self.assertEqual(dk["early_exit"], [1])
        self.assertEqual(
            [[len(seq) for seq in x["stores"]] for x in stats.values()],
            [[9, 8], [32], [16]],
        )
        check_lean("""import Hcu.Check.Dense
open Hcu.Attention.Dense
def p : Program := #[
  ⟨0,.arg 28 4 180⟩,⟨1,.ready⟩,⟨2,.alu 13 0 28 128⟩,⟨3,.test 4 6⟩,
  ⟨4,.fork 5⟩,⟨5,.sync⟩,⟨6,.stop⟩]
theorem result :
    Total p 0 7 [(5,false)] [[]] ∧
    check p [(5,false)] [[]] 6 (initial 0) = false ∧
    check (p.set! 1 ⟨1,.go 2⟩) [(5,false)] [[]] 7 (initial 0) = false ∧
    check (p.set! 4 ⟨4,.fork 6⟩) [(5,false)] [[]] 7 (initial 0) = false ∧
    check (p.set! 4 ⟨4,.fork 1⟩) [(5,false)] [[]] 7 (initial 0) = false ∧
    check (p.set! 3 ⟨3,.test 5 6⟩) [(5,false)] [[]] 7 (initial 0) = false := by
  exact ⟨total (by decide +kernel), by decide +kernel⟩
#print axioms result
""")

    def test_dense_liveness_and_raw_mutations(self):
        check_lean("""import Hcu.Check.Dense
open Hcu.Attention.Dense
def p : Program := #[⟨1,.alu 6 8 4 129⟩,⟨2,.stop⟩]
def code : Hcu.Attention.Raw.Code := #[0xbf800000,0x81088104,0xbf810000]
def facts : Array Nat := #[16,16,0]
theorem result :
    protectedFlow code p facts = true ∧
    protectedFlow code p #[0,0,0] = false ∧
    protectedFlow (code.set! 0 0xbe840080) p facts = false ∧
    protectedFlow (code.set! 0 0x7e080501) p facts = false ∧
    protectedFlow (code.set! 0 0xbf8a0000) p facts = false ∧
    protectedFlow (code.set! 0 0xbf840001) p facts = false ∧
    protectedFlow (code.set! 1 0x81088105) p facts = false ∧
    protectedFlow (code.set! 0 0xffffffff) p facts = false := by decide +kernel
#print axioms result
""")

    def test_mismatched_barriers_deadlock(self):
        check_lean("""import Hcu.Sem.Rendezvous
open Hcu.Rendezvous
def stuck : Group := [[(2,false)],[(3,false)]]
theorem result : ¬ Safe stuck := by
  intro h
  rcases h.1 stuck .here with stop | ⟨s, step⟩
  · have := stop [(2,false)] (by simp [stuck])
    contradiction
  · generalize eq : stuck = g at step
    cases step with
    | work l r pc w =>
      cases l with
      | nil => simp [stuck] at eq
      | cons head l =>
        cases l with
        | nil => simp [stuck] at eq
        | cons => simp [stuck] at eq
    | release pc tails ne =>
      cases s with
      | nil => contradiction
      | cons head tail =>
        cases tail with
        | nil => simp [stuck] at eq
        | cons =>
          simp [stuck] at eq
          omega
#print axioms result
""")

    def test_store_bypass_and_kind(self):
        check_lean("""import Hcu.Check.Dense
open Hcu.Attention.Dense
def p : Program := #[⟨0,.fork 2⟩,⟨1,.store 2 7 16⟩,⟨2,.stop⟩]
def c : Hcu.Attention.Raw.Code :=
  #[0xbf840002,Hcu.Attention.Raw.two 0xdc708010 0x7f0702,0xbf810000]
theorem result :
    GroupTotal p 0 3 [] [[],[1]] ∧
    check p [] [[]] 3 (initial 0) = false ∧
    check p [] [[1]] 3 (initial 0) = false ∧
    protectedFlow c p #[0,0,0] = true ∧
    linked c (p.set! 1 ⟨1,.store 2 8 16⟩) = false ∧
    linked c (p.set! 1 ⟨1,.store 2 7 32⟩) = false ∧
    linked c #[⟨0,.fork 1⟩,⟨2,.stop⟩] = false := by
  exact ⟨groupTotal (by decide +kernel), by decide +kernel⟩
#print axioms result
""")

    def test_tile_store_coverage(self):
        check_lean("""import Hcu.Check.Placement
open Hcu.Attention.Dense Hcu.Attention.Placement
def p : Program := ((List.range 8).map fun i => Row.mk i (.store 0 1 (16*i))).toArray
theorem result :
    ByteCover p 0 (List.range 8) ∧
    ready (p.set! 7 ⟨7,.store 0 1 96⟩) 0 [List.range 8] = false ∧
    ready (p.set! 2 ⟨2,.store 4 1 32⟩) 0 [List.range 8] = false ∧
    ready p 0 [List.range 7] = false ∧
    (∀ t j b, Hits true 63 63 t j b → t = 255 ∧ j = 7 ∧ b = 1) := by
  refine ⟨byteCover (allowed := [List.range 8]) (by decide +kernel) (by simp),
          by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro t j b h
  exact unique h
#print axioms result
""")

    def test_exec_branches(self):
        check_lean("""import Hcu.Check.Exec
open Hcu.Attention.Exec
def c : Hcu.Attention.Raw.Code := #[0xbf840001,0xbf800000,0xbf810000]
theorem result :
    Full c false ∧
    accepts (c.set! 1 0xbe80200c) false = false ∧
    accepts (c.set! 1 0x87fe007e) false = false ∧
    transfer true true (.other false) = false ∧
    transfer true false .restore = true ∧
    transfer false true (.other true) = false ∧
    transfer false true .save = true := by
  exact ⟨certify (by decide +kernel), by decide +kernel⟩
#print axioms result
""")

    def test_dense_grid_high_carry_and_second_tile(self):
        check_lean("""import Hcu.Check.Address
open Hcu.Attention.Output Hcu.Attention.Address
def last : Site := ⟨0,1,3,255,7,1⟩
def base := 2^32 - 128
theorem result :
    canonical .dv 127 1 63 = last ∧
    canonical .dk 127 1 63 = {last with ver := 2} ∧
    canonical .dq 127 1 63 = {last with ver := 1} ∧
    canonical .out 127 1 63 = {last with ver := 0, x := 1} ∧
    addr .dv base last 112 = base+32766 ∧
    addr .dk base {last with ver := 0} 112 = base+16382 ∧
    addPair (2^32-1) 1 = 2^32 ∧
    addPair (2^64-1) 1 = 0 ∧
    ¬ Regions (fun _ => base) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro h
  have z := h.2 .out .dk (by decide)
  dsimp only at z
  omega
#print axioms result
""")

    def test_dense_address_register_replacement(self):
        check_lean("""import Hcu.Check.Address
open Hcu.Attention.Address
def addr : Hit := ⟨890,5,expected .dq 0⟩
def wrongHigh : Hit := {addr with terms := (addr.terms.1,(expected .dq 1).2)}
def lostCarry : Hit := {addr with terms := (addr.terms.1,.lit 0)}
theorem result :
    check 2 addr = true ∧ check 2 wrongHigh = false ∧
    check 2 {addr with pc := 944} = false ∧ check 2 lostCarry = false ∧
    check 2 {addr with addr := 4} = false ∧ accepts #[] 2 = false := by
  decide +kernel
#print axioms result
""")

    def test_entry_origin_and_store_join(self):
        check_lean("""import Hcu.Check.StoreJoin
open Hcu.Attention
def readArg (base : Nat) (words : List Nat) : Option Entry.Tag := do
  let mut f := Entry.initial 0
  f ← Entry.update f (0xc0060002+48*64) base
  for w in words do f ← Entry.update f w 0
  return Entry.reg f 48
def s : Pack.Route := ⟨0,5,0,0,0,0,0,0,0⟩
def hit : Address.Hit := ⟨0,0,Address.expected .out 0⟩
def fits (a : Nat) (stores : List Nat) (j : Nat) :=
  StoreJoin.slot #[Raw.two (0xdc708000+16) (0x7f0500+a)] 0 [s] [stores] [hit] 0 j
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem result :
    readArg 0x70 [] = some (.pending 0x70) ∧
    readArg 0x70 [0xbf8cc07f] = some (.ptrLo .out) ∧
    readArg 0x78 [0xbf8cc07f] = some .lost ∧
    readArg 0x70 [0xbf8cc07f,0xbeb00080] = some .zero ∧
    fits 0 [0] 1 = true ∧ fits 1 [0] 1 = false ∧ fits 0 [0] 0 = false ∧
    fits 0 [0,0] 1 = false ∧ fits 0 [] 1 = false := by
  decide +kernel
#print axioms result
""")

    def test_terminal_component_slots(self):
        check_lean("""import Hcu.Check.Entry
open Hcu.Attention Hcu.Attention.Entry
def o := expected .out 0 5
def k := expected .dk 2 4
def v := expected .dv 3 2
def q := expected .dq 1 0
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem result :
    o = .packed ⟨.normalize,History.schedule .out 662,1⟩ ⟨.normalize,History.schedule .out 663,1⟩ ∧
    k = .packed ⟨.scale,History.schedule .dk 1042,0⟩ ⟨.scale,History.schedule .dk 1043,0⟩ ∧
    v = .packed ⟨.plain,History.schedule .dv 829,2⟩ ⟨.plain,History.schedule .dv 830,2⟩ ∧
    q = .packed ⟨.scale,History.schedule .dq 788,0⟩ ⟨.scale,History.schedule .dq 789,0⟩ ∧
    adjust .scale (.component ⟨.scale,History.schedule .dq 788,0⟩) = .lost ∧
    append 1 (.mac 22 1 3) (.component ⟨.plain,[],0⟩) = .lost ∧
    append 0 (.mac 22 1 3) .lost = .lost ∧
    History.schedule .out 659 =
      [.mac 398 24 14,.mac 408 63 55,.mac 418 65 55,.mac 428 67 55,.rescale,
       .mac 629 65 33,.mac 639 55 33,.mac 649 57 33,.mac 659 29 33] ∧
    adjust .normalize .lost = .lost := by
  decide +kernel
#print axioms result
""")

    def test_dense_pipeline(self):
        check_lean("""import Hcu.Check.Pipeline
open Hcu.Attention.Pipeline
def init : State := {}
def write (s : State) := produce s 0 0xe05d1000 0x0c0a0030
  (fun stride base => stride == 1024 && base == 0)
def read (s : State) := tick s 0 280 0 0xd9fe0000 0x0c00002d
  (fun _ _ => false) (fun i base => i == 301 && base == 0)
def w := (write init).getD init
def r := (read (w.wait 0 0).barrier).getD init
def reuse (s : State) := write {s with buffer := {s.buffer with sent := 6}, reader := s.reader.set! 1 1}
theorem result :
    (read (w.wait 1 0).barrier).isNone = true ∧
    (read (w.wait 0 0)).isNone = true ∧
    r.ds.sent = 1 ∧
    (reuse (r.wait 0 1).barrier).isNone = true ∧
    (reuse (r.wait 0 0)).isNone = true ∧
    (reuse (r.wait 0 0).barrier).isSome = true ∧
    (tick r 0 281 0 0x7e180280 0 (fun _ _ => false) (fun _ _ => false)).isNone = true ∧
    (r.wait 0 0).pending.isEmpty = true ∧
    source 2 741 1 0xd9f00000 = (13,0) ∧ source 1 852 1 0xd9fe0000 = (19,0) := by
  decide +kernel
#print axioms result
""")

    def test_dense_buffer_and_lane_map(self):
        check_lean("""import Hcu.Check.Lanes
open Hcu.Attention.Fetch Hcu.Attention.Lanes
def tag := planned 2 0
def file : State := {file := Id.run do
  let mut f := Array.replicate 512 Word.lost
  f := (f.set! 16 tag.low).set! 17 tag.descriptor
  f := (f.set! 18 tag.limit).set! 19 tag.mode
  return (f.set! 12 tag.scalar).set! 321 tag.vector}
theorem result :
    aligned ∧
    (bindPacket file 2 0xe05d1000 0x0c040041).isSome = true ∧
    (bindPacket file 2 0xe0551000 0x0c040041).isNone = true ∧
    (bindPacket {file with file := file.file.set! 17 (.hi .k {})}
      2 0xe05d1000 0x0c040041).isNone = true ∧
    bufferAddress (fun _ => 0) (planned 0 1) 1 255 = some 32752 ∧
    bufferAddress (fun _ => 0) (planned 1 11) 1 255 = some 32760 ∧
    bufferAddress (fun _ => 0) (planned 2 15) 0 0 = some 12288 ∧
    ownerB true 63 63 = 255 ∧ ownerB false 63 63 = 255 ∧
    role 1 0 = .q ∧ role 1 2 = .dout ∧ role 1 6 = .dout ∧ role 1 8 = .q ∧
    writer 63 3 3 15 = 255 ∧ outCol 63 3 3 = 63 := by
  exact ⟨alignment, by decide +kernel⟩
#print axioms result
""")

    def test_dense_statistics(self):
        check_lean("""import Hcu.Check.Fetch
open Hcu.Attention.Fetch
def table : State := {
  stats := (statistics 1).take 8
  file := (((Array.replicate 512 Word.lost).set! 16 (.lo .lse {const := 256,head := 512})).set! 17 (.hi .lse {const := 256,head := 512})).set! 433 (.val {lane := 1}) }
theorem result :
    (observe table 1 0xdc5c9f00 0x601000b1).isSome = true ∧
    (observe table 1 0xdc5c9f40 0x601000b1).isNone = true ∧
    (observe table 1 0xdc5c8000 0x601000b1).isNone = true ∧
    (observe table 1 0xdc5c9f00 0x601400b1).isNone = true ∧
    statRow 1 0 0 = 64 ∧ statRow 1 3 63 = 124 ∧
    statRow 1 8 0 = 0 ∧ statRow 1 15 63 = 60 ∧
    statRow 2 3 255 = 127 ∧ statPort 2 3 = .delta ∧
    address (fun _ => 0) (stat 2 3) 1 0 255 = some 1020 := by
  decide +kernel
#print axioms result
""")

    def test_dense_global_panels(self):
        check_lean("""import Hcu.Check.Fetch
open Hcu.Attention.Fetch
def pair := expected 0 0
def start : State := {file := (Array.replicate 512 Word.lost).set! 257 pair.low
                       |>.set! 258 pair.high}
def wrong : State := {start with file := start.file.set! 258 (.hi .k (panel 0 0))}
theorem result :
    (accept start 0 0xdc5c8000 0x047f0001).isSome = true ∧
    (accept wrong 0 0xdc5c8000 0x047f0001).isNone = true ∧
    (accept start 0 0xdc5c8040 0x047f0001).isNone = true ∧
    (accept start 0 0xdc5c8000 0x047f0002).isNone = true ∧
    address (fun _ => 4294967280) (expected 2 7) 1 0 255 =
      some (4294967280+32752) ∧
    row 1 7 0 255 = 127 ∧ col 7 255 = 56 ∧
    adc (.hi .q {}) (lit 0) (.carry .k {} (panel 0 0)) = .lost ∧
    adc (.hi .q {}) (lit 0) (.carry .q {} (panel 0 0)) = pair.high := by
  decide +kernel
#print axioms result
""")

    def test_dense_operands(self):
        check_lean("""import Hcu.Check.Operands
open Hcu.Attention.Operands
def a : Cell := ⟨0,1,0,2⟩
def b : Cell := ⟨0,1,1,2⟩
def facts : Facts := ⟨fun _ => true, fun _ => false, fun _ _ => false,
                       fun _ => false, fun _ => false, false, fun _ _ => false, fun _ _ => false, none, none⟩
def input : State := { file := #[.left false 0 0 0, .left false 0 0 1,
  .right false 0 0 0 0, .right false 0 0 0 1, .lost, .lost, .lost, .lost] }
def once := issue input facts 0 33 0xffd40004 (256+512*258+2^18*260) 0
theorem result :
    pack (.prob a) (.prob b) = .packed false a ∧
    pack (.ds a) (.ds b) = .packed true a ∧
    pack (.prob a) (.ds b) = .lost ∧
    pack (.ds b) (.ds a) = .lost ∧
    pack (.prob a) (.prob {b with visit := 1}) = .lost ∧
    row 1 a = 8 ∧ row 2 a = 1 ∧
    once.isSome = true ∧
    (once.bind fun s => issue s facts 0 35 0xffd40004 (256+512*258+2^18*260) 0).isNone = true ∧
    (issue input facts 0 33 0xffd40004 (256+512*259+2^18*260) 0).isNone = true ∧
    globalRead 1 0 none (some 8) = .lse 16 ∧
    globalRead 1 0 none none = .lost := by
  decide +kernel
#print axioms result
""")

    def test_online_denominator(self):
        check_lean("""import Hcu.Check.Entry
open Hcu.Attention Hcu.Attention.Entry
def a := RowMax.Support.mk 0xffffffff0000 0 0 0
def b := RowMax.swap a true
def c := RowMax.merge a b
set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem result :
    sumTag (.terms a) (.terms a) = .lost ∧
    sumTag (.terms a) (.terms b) = .terms c ∧
    scalarSum 757 (.terms c) (.terms (RowMax.swap c false)) = .denominator ∧
    scalarSum 757 (.terms c) (.terms (RowMax.swap c true)) = .lost ∧
    scalarSum 719 (.terms RowMax.total) .sinkExp = .denominator ∧
    scalarSum 719 (.terms c) .sinkExp = .lost ∧
    scalarSum 719 (.terms RowMax.total) .sinkPending = .lost ∧
    shiftScore (.component ⟨.plain,RowMax.chain false 0,0⟩) .logScale (.offset true) = .lost ∧
    shiftScore (.component ⟨.plain,RowMax.chain false 0,0⟩) .logScale (.offset false) =
      .shifted ⟨1,0,0,0⟩ := by
  decide +kernel
#print axioms result
""")

    def test_packed_stores(self):
        check_lean("""import Hcu.Check.Pack
open Hcu.Attention Hcu.Attention.Pack
def r : Route := ⟨4,5,3,1,2,0,6,1,7⟩
def c : Raw.Code := #[low r,upper r,0x7e100201,join r,Raw.two 0xdc708000 0x7f0508,0xbf810000]
def p : Dense.Program := #[⟨4,.store 8 5 0⟩]
theorem result :
    Checked c p [r] ∧
    accepts (c.set! 2 0x7e020201) p [r] = false ∧
    accepts (c.set! 2 0x7e040201) p [r] = false ∧
    accepts (c.set! 2 0xbf820000) p [r] = false ∧
    accepts (c.set! 1 (upper r + 2^32)) p [r] = false ∧
    accepts (c.set! 4 (Raw.two 0xdc708000 0x7f0608)) p [r] = false ∧
    accepts c p [] = false ∧
    accepts c p [{r with x := 4}] = false := by
  exact ⟨certify (by decide +kernel), by decide +kernel⟩
#print axioms result
""")
