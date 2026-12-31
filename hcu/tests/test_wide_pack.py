import unittest

from hcu_verify.pipeline import check_lean


class WidePackTest(unittest.TestCase):
    def test_query_choice(self):
        check_lean("""import Hcu.Check.QueryLink
open Hcu.Attention Hcu.Attention.QueryLink
-- A finite register and a -Inf literal enter the same conditional.
-- Include the raw compare and OR, and a later write of s[4:5].
def c : Raw.Code := Id.run do
  let mut c := Array.replicate 973 0x7e000300
  for (i,w) in [(780,Raw.two 0x7fca02ff QBias.negInf),
      (912, Raw.two 0xffd400a9 0x6a61723),
      (930,0x6803c855), (942,0x7e1e03a9), (964,0x6c2202bf),
      (965,0x7d83bd11), (968,0x6c2002c0),
      (969,Raw.two 0xd0c10004 0x3bd10), (970,0x87ea046a),
      (971,Raw.two 0xd0c10004 0x3bf11), (972,0x01521fe5)] do
    c := c.set! i w
  return c
def l := Reconverge.expand [(973,1)]
def window := [972,942,912,780]
#guard sample c false 972 106 = some ⟨222,0⟩
#guard sample c false 972 4 = some ⟨223,1⟩
#guard sample c false 969 106 = some ⟨222,1⟩
#guard sample c false 968 4 = none
#guard probe (c.set! 970 0) l (QueryMask.standard false 1 0) window 425 = none
theorem result :
    probe c l (QueryMask.standard false 1 0) window 425 = some (true,[972]) ∧
    probe (swap c) l (QueryMask.standard false 1 0) window 425 = some (false,[972]) ∧
    probe c l (QueryMask.standard false 0 0) window 425 = some (false,[972]) ∧
    probe (swap c) l (QueryMask.standard false 0 0) window 425 = some (true,[972]) := by
  decide +kernel
#print axioms result
""")

    def test_kv_choice(self):
        check_lean("""import Hcu.Check.KVLink
open Hcu.Attention Hcu.Attention.KVLink
def v : Array (Option Bool) := #[none,some false,some true]
#guard sample false v 1187 106 == none
#guard sample false v 1188 106 == some false
#guard sample false v 1189 106 == some true
#guard sample false v 1189 4 == none
#guard sample true v 1189 106 == none
#guard sample false v 1190 106 == none
theorem result : branch false 1185 1249 true = true ∧
    branch false 1185 1249 false = false ∧ branch false 1248 1249 false = true ∧
    branch true 3087 3151 true = true ∧ branch true 3150 3151 true = false ∧
    sentinel false 432 = true ∧ sentinel true 432 = false ∧ sentinel true 72 = true := by
  decide +kernel
#print axioms result
""")

    def test_query_mask_slice(self):
        check_lean("""import Hcu.Check.QueryMask
open Hcu.Attention Hcu.Attention.QueryMask
def input : QueryMask.State :=
  let s : QueryMask.State := ⟨Array.replicate 256 .unknown,Array.replicate 108 none⟩
  save (put (put s 1 (.index 64)) 15 (.score 169)) 106 ⟨222,1⟩
def arm (merge : Nat) : Option Atom := do
  let s ← step false input 0x6c2002c0
  let t ← step false s (Raw.two 0xd0c10004 0x3bd10)
  let u ← step false t merge
  let v ← step false u 0x1521fe5
  return read v 169
#guard (step false input 0x7fbc030f).isNone
#guard (step false input 0x7fca030f).isNone
#guard (step false input 0x87ea046a).isNone
#guard (step false (save input 4 ⟨223,0⟩) 0x87ea046a).isNone
#guard (step true input 0x6803c855).isNone
theorem result : arm 0x87ea046a = some (.selected 169 ⟨222,0⟩) ∧
    arm 0x87ea6a6a = some (.selected 169 ⟨222,1⟩) ∧
    holds (standard false 1 0) ⟨222,0⟩ ∧ ¬ holds (standard false 1 0) ⟨222,1⟩ ∧
    (standard true 0 0).bypass = false ∧ (standard true 1 0).bypass = true ∧
    key ⟨true,0,0⟩ 0 0 = 128 ∧ key ⟨true,1,0⟩ 0 0 = 129 ∧
    query ⟨false,4,1⟩ 0 = 64 := by decide +kernel
#print axioms result
""")

    def test_query_panel(self):
        check_lean("""import Hcu.Check.QueryPanel
open Hcu.Attention Hcu.Attention.QueryPanel
def q : DeltaUse.Slot := ⟨false,0,1⟩
def op : Step := ⟨912,169,35,11,169,540,540,896,9,900,3,3⟩
def c : Raw.Code := (Array.replicate 897 0).set! 896 (Raw.two 0xd9fe3000 0x090000d6)
#guard step c q 7 op
#guard !step (edit c) q 7 op
#guard !step c q 6 op
#guard !step c ⟨false,1,1⟩ 7 op
#guard !step (c.set! 896 (ds 10 12288)) q 7 op
#guard !step (c.set! 896 (Raw.two 0xd9fe3000 0x090000d5)) q 7 op
theorem result : producer q 0 0 = 4 ∧ Fetch.bufferRow false 0 (producer q 0 0) = 16 ∧
    QueryMask.key q 1 0 = 16 ∧ QueryMask.key ⟨false,1,0⟩ 1 0 = 1 ∧
    QueryMask.query q 1 = 1 ∧ QueryMask.query q 1 < QueryMask.key q 1 1 ∧
    producer ⟨false,3,3⟩ 255 15 = 255 := by decide +kernel
#print axioms result
""")

    def test_kv_mask_slice(self):
        check_lean("""import Hcu.Check.KVMaskInputs
open Hcu.Attention Hcu.Attention.KVMask
def input : KVMask.State :=
  let st : KVMask.State := ⟨Array.replicate 256 .absent,none⟩
  put (put (put st 135 (.pos 64)) 10 (.score 131)) 1 .neg
def arm (delta cmp : Nat) : Option Atom := do
  let s ← step false delta input 0x6cf70ec0
  let t ← step false delta s cmp
  let u ← step false delta t 0x0106030a
  return read u 131
def words : Raw.Code := Id.run do
  let mut c := Array.replicate 968 0
  for (pc,w) in [(425,0x20560082),(429,0x2616008f),(433,0x261856b0),
    (745,0x2932170c),(794,0x2726568c),(954,0x680d3205),
    (960,0x6c0c0c42),(967,0x1b460cc1)] do c := c.set! pc w
  return c
#guard index words false 17 129 == some (4,1)
#guard index (editLane words) false 17 129 == some (0,1)
#guard index (words.set! 960 0x6c0c0c41) false 17 129 == none
#guard index words false 17 0 == none
theorem result : arm 0 0x7d83477b = some (.score 131) ∧
    arm 1 0x7d83477b = some .neg ∧ arm 0 0x7d8d477b = some .neg ∧
    arm 1 0x7d8d477b = some (.score 131) ∧
    arm 0 0x7d83457b = none ∧ arm 0 0x7d83477c = none := by decide +kernel
#print axioms result
""")

    def test_score_branch_sources(self):
        check_lean("""import Hcu.Check.LogitPath
open Hcu.Attention Hcu.Attention.LogitPath
def g : Sync.Graph := #[.edge 1 1,.edge 2 2,.edge 3 5,.edge 4 4,.edge 5 5,.edge 6 6,.halt]
def c : Raw.Code := #[Raw.two 0x7fca02ff 0xff800000, Raw.two 0xffd400a9 0x06a61723,
  0xbf870002,0x7e1e03a9,0x01521fe5,0xbf800000,0xbf810000]
def m := c.set! 3 0x7e1e03aa
def other := (c.set! 2 0xbf870003).set! 4 (Raw.two 0xd10000a9 (256+229 + 512*(256+15) + 262144*4))
def labels : Reconverge.Labels := Array.replicate 7 .full
def f : Flow := { (default : Flow) with affine := 6, score := 169 }
def p := CausalSource.parents g
def live := [5,4,3,2,1,0]
def jump := [5,2,1,0]
def trace (u : Raw.Code) (mask : Nat) (xs : List Nat) (r : Nat) :=
  match LogitPath.replay u labels (fun _ cc => cc == mask) 1 r xs (256+169) with
  | some (.matrix [0]) => 1
  | some (.masked 0 [] 485) => 2
  | _ => 0
#guard LogitPath.closed c labels p 1 169 f
#guard LogitPath.closed other labels p 1 169 f
#guard !LogitPath.closed m labels p 1 169 f
#guard !LogitPath.closed m labels p 1 170 f
#guard !LogitPath.closed (c.set! 0 (Raw.two 0x7fca02ff 0)) labels p 1 169 f
#guard !LogitPath.closed c (labels.set! 4 .free) p 1 169 f
theorem result : trace c 106 live 169 = 1 ∧ trace c 4 live 169 = 2 ∧
    trace other 4 live 169 = 1 ∧ trace other 106 live 169 = 2 ∧
    trace m 106 live 169 = 0 ∧ trace m 106 live 170 = 1 ∧
    trace m 4 live 169 = 2 ∧ trace m 106 jump 169 = 1 ∧ trace m 106 jump 170 = 0 ∧
    trace c 4 jump 169 = 1 ∧ trace c 4 [4,3,2,1] 169 = 0 := by decide +kernel
#print axioms result
""")

    def test_direct_gradient_source(self):
        check_lean("""import Hcu.Check.Direct
open Hcu.Attention
def f : Flow := { (default : Flow) with dpPC := 1199, dp := 16, mul := 1245 }
def step (i : Nat) : Step := { (default : Step) with pc := 1192+i, dst := 13 }
def chain : Chain := ⟨8,false,0,(List.range 8).map step⟩
theorem result :
    Direct.accepts [chain] [f] = true ∧
    Direct.accepts [{ chain with transposed := true }] [f] = false ∧
    Direct.accepts [{ chain with steps := chain.steps.tail }] [f] = false ∧
    Direct.accepts [chain] [{ f with dpPC := 1198 }] = false ∧
    Direct.accepts [chain] [{ f with dp := 17 }] = false ∧
    Direct.accepts [chain] [{ f with dp := 12 }] = false := by decide +kernel
#print axioms result
""")

    def test_gain_provenance(self):
        check_lean("""import Hcu.Check.Gain
open Hcu.Attention Hcu.Attention.Gain
def c : Raw.Code :=
  #[Raw.two 0xc0021402 0xdc,Raw.two 0xc00e0b02 0x40,0xbf8cc07f,0xbe862106,
    0xbed10050,0x7e127050,0xbf810000]
def g := (Sync.graph c).getD #[]
def l : Reconverge.Labels := Array.replicate 7 .full
def r : Route := ⟨0,2,4,5,80,9⟩
def valid (w : Raw.Code) := group w g (CausalSource.parents g) l 0xdc r
#guard valid c
#guard !valid (c.set! 0 (Raw.two 0xc0021402 0xd8))
#guard !valid (c.set! 0 (Raw.two 0xc0021401 0xdc))
#guard !valid (c.set! 1 (Raw.two 0xc00e1402 0x40))
#guard !valid (c.set! 2 0xbf8cc17f)
#guard !valid (c.set! 3 (0xbe802100+65537*80))
#guard !valid (c.set! 4 0xbed10051)
#guard !valid (c.set! 5 0x7e127052)
#guard !group c g (CausalSource.parents g) (l.set! 5 .free) 0xdc r
theorem result : batch c 0 2 80 0xdc = true ∧
    stable c 3 80 = true ∧ stable c 3 7 = false ∧ stable c 3 6 = false ∧
    stable c 3 126 = false ∧ stable c 3 127 = false ∧
    linear (g.set! 5 (.edge 1 6)) 2 = false := by decide +kernel
#print axioms result
""")

    def test_iteration_closure_and_scalar_preservation(self):
        check_lean("""import Hcu.Check.KBiasFault
open Hcu.Attention
def graph : Sync.Graph := #[.edge 1 1,.edge 2 2,.edge 3 3,.halt]
def labels := CausalK.proposeFor (fun _ => false) graph .kv 0
def rev := Iteration.reverseEdges graph .kv 0 labels
def code : Raw.Code := #[Raw.two 0xbedb00ff 0xff800000,Raw.two 0xe05d1000 0x4c140001,
  0xbf800000,0x7c9a665b]
def acc (c : Raw.Code) (j : Nat) :=
  Iteration.link c rev ⟨0,j⟩ ⟨3,0⟩ 91
#guard acc code 0 && !acc code 1
#guard !Iteration.covers graph .kv 0 labels (rev.set! (Iteration.key 2 0) [])
#guard !acc (code.set! 1 (Raw.two 0xbedb00ff 0)) 0
#guard !Iteration.ldsRead (code.set! 1 (Raw.two 0xe05d0000 0x4c140001)) 1
#guard !Iteration.ldsRead (code.set! 1 (Raw.two 0xe05d1000 0x4c1a0001)) 1
#guard !Iteration.ldsRead (code.set! 1 (Raw.two 0xe05d1000 0x68140001)) 1
#guard !Iteration.ldsRead (code.set! 1 (Raw.two 0xe05d1000 0x4c140101)) 1
#guard !Iteration.stable code 1 106
theorem result : Iteration.Valid graph .kv 0 rev ∧
    (acc code 0 = true → Iteration.Reaches code graph .kv 0 ⟨0,0⟩ ⟨3,0⟩ 91) ∧
    ¬ Iteration.Reaches code graph .kv 0 ⟨0,1⟩ ⟨3,0⟩ 91 := by
  have valid : Iteration.Valid graph .kv 0 rev :=
    Iteration.valid (l:=labels) (ev:=#[]) (obs:=fun _ => false) (by decide +kernel) (by decide +kernel)
  refine ⟨valid,Iteration.reaches valid,?_⟩
  have tr : CausalK.Trace graph .kv 0 0 0 3 [2,1,0] :=
    .next (.next (.next .start (n:=.edge 1 1) (by decide) (Or.inl rfl) (by decide) (by decide))
       (n:=.edge 2 2) (by decide) (Or.inl rfl) (by decide) (by decide))
       (n:=.edge 3 3) (by decide) (Or.inl rfl) (by decide) (by decide)
  intro h
  obtain ⟨gap,y,eq,path,_⟩ := h 0 _ tr
  change [2,1,0] = gap ++ 0::y at eq
  have hy : y = [] := by
    have len : gap.length + y.length = 2 := by
      have := congrArg List.length eq
      simp at this
      omega
    match gap with
    | [] => simp at eq
    | [_] => simp at eq
    | _::_::_ => exact List.length_eq_zero_iff.mp (by simp at len; omega)
  subst y
  change CausalK.Trace graph .kv 0 0 1 0 [] at path
  have start : ∀ t, CausalK.Trace graph .kv 0 0 t 0 [] → t = 0 := by
    intro t h
    cases h
    rfl
  exact Nat.one_ne_zero (start _ path)
#print axioms result
""")

    def test_reverse_lse_routing(self):
        check_lean("""import Hcu.Check.KBiasFault
open Hcu.Attention Hcu.Attention.KBias
def f : Flow := { (default : Flow) with affine := 1346, bias := 199 }
def code : Raw.Code :=
  let c := (Array.replicate 1347 0xbf800000).set! 1069 (Raw.two 0xbedb00ff 0xff800000)
  let u := c.set! 1300 (Raw.two 0x0a0866ff QBias.scaleWord)
  let v := u.set! 1331 0x7c9a665b
  let x := v.set! 1336 (Raw.binary 0 198 177 4)
  x.set! 1341 (0x7e000300+131072*199+198)
def binds (c : Raw.Code) (r : DeltaUse.Slot) :=
  (discover c r f).any (KBias.encoded c r f)
#guard binds code original && !binds code adjacent
#guard !binds (KBias.edit code) original && binds (KBias.edit code) adjacent
#guard !binds (code.set! 1331 0x7c9a685b) original && !binds (code.set! 1331 0x7c9a685b) adjacent
#guard !binds (code.set! 1341 0xbf800000) original
theorem result : KBias.load original 0 = ⟨802,0⟩ ∧ KBias.load original 1 = ⟨1387,1⟩ ∧
    KBias.load original 2 = ⟨1387,2⟩ ∧ KBias.load ⟨true,0,3⟩ 1 = ⟨3293,1⟩ ∧
    KBias.row original 1 0 = 64 ∧ KBias.row adjacent 1 0 = 65 ∧
    KBias.row original 2 0 = 0 := by decide +kernel
#print axioms result
""")

    def test_query_lse_sign_and_dominance(self):
        check_lean("""import Hcu.Check.QBias
open Hcu.Attention Hcu.Attention.QBias
def original : Raw.Code :=
  let c := Array.replicate 780 0xbf800000
  let d := c.set! 701 (Raw.two 0xbe8d00ff 0xff800000)
  let e := d.set! 706 (Raw.two 0x0a1008ff 0xbfb8aa3b)
  let f := e.set! 710 0x7c9a080d
  (f.set! 717 0x01841109).set! 778 0x7f8603c2
def lo := QueryStats.lower
#guard QBias.encoded scaleWord original lo
#guard !QBias.encoded scaleWord (QBias.edit original) lo
#guard QBias.encoded (changed lo) (QBias.edit original) lo
#guard !QBias.encoded scaleWord (original.set! 710 0x7c9a0a0d) lo
#guard !QBias.encoded scaleWord (original.set! 717 0x01841108) lo
#guard !QBias.encoded scaleWord (original.set! 778 0x7f8603c4) lo
def parents : CausalSource.Pred := #[[],[0],[1],[2]]
def code : Raw.Code := #[0xbf800000,0x7c9a080d,0xbf800000,0x01841109]
def flag : Link := ⟨1,3,106⟩
#guard QBias.link code parents flag
#guard !QBias.link (code.set! 2 0x7c9a0a0d) parents flag
#guard !QBias.link code (parents.set! 3 [0,2]) flag
def branch : CausalSource.Pred := (Array.replicate 660 []).set! 639 [638,636]
#guard CausalSource.pred (QBias.window lo branch) 639 == [638]
#guard CausalSource.pred (QBias.window QueryStats.upper branch) 639 == [638,636]
theorem result : QueryStats.enabled ⟨true,false⟩ 0 = true ∧
    QueryStats.enabled ⟨true,false⟩ 1 = false ∧
    WaveMachine.qLive 0 true false = true ∧ WaveMachine.qLive 1 true false = false ∧
    scaleWord ^^^ changed lo = 0x80000000 := by decide +kernel
#print axioms result
""")

    def test_statistics_wait_and_routing(self):
        check_lean("""import Hcu.Check.DeltaUse
open Hcu.Attention
def g : Sync.Graph := #[.edge 1 1,.edge 2 2,.edge 3 3,.halt]
def c : Raw.Code := #[Raw.two 0xdc508000 0xd77f0006,0xbf8c0f70,
  Raw.binary 0x04000000 1 13 215,0xbf810000]
def table : QueueAge.Code := #[
  ⟨0,2^471,1,16,16,[1],[]⟩,⟨0,0,0,0,16,[2],[(0,0)]⟩,
  ⟨2^471,0,0,16,16,[3],[]⟩,⟨0,0,0,16,16,[],[]⟩]
def late : QueueAge.Code := table.set! 1 ⟨0,0,0,1,16,[2],[(0,0)]⟩
#guard VMHistory.bound c g table
#guard !VMHistory.bound (c.set! 1 0xbf8c0f71) g table
#guard !VMHistory.bound c (g.set! 0 (.edge 1 2)) table
#guard !VMHistory.bound (c.set! 0 0xbf800000) g table
#guard QueueAge.check table && !QueueAge.check late
theorem drain : VMHistory.Drained c [1] := by
  have path : WidePack.Arrive g 2 [1,0] :=
    .next (.next .start (n:=.edge 1 1) (by decide) (Or.inl rfl))
      (n:=.edge 2 2) (by decide) (Or.inl rfl)
  exact VMHistory.discharged (g:=g) (p:=0) (i:=2) (ys:=[]) (by decide +kernel)
    (QueueAge.safe (c:=table) (by decide +kernel)) (by decide +kernel) (by decide +kernel) path
open DeltaUse
def lo : Slot := ⟨false,0,0⟩
def hi : Slot := ⟨false,4,0⟩
def nextWord : Slot := ⟨false,1,0⟩
theorem result : VMHistory.Drained c [1] ∧
    issue true lo = 664 ∧ issue true hi = 665 ∧ dst true lo = 215 ∧ dst true hi = 216 ∧
    index true hi 0 0 = 64 ∧ index false lo 0 1 = 64 ∧ index false nextWord 0 1 = 65 ∧
    issue false lo = 1257 ∧ issue false nextWord = 1257 ∧ dst false nextWord = 144 ∧
    VMHistory.threshold #[0xbf8c4070] 0 = 16 := by
  exact ⟨drain,by decide +kernel⟩
#print axioms result
""")

    def test_reverse_statistics(self):
        check_lean("""import Hcu.Check.KVStats
open Hcu.Attention KVStats
def raw := (Array.replicate 1388 0).set! 1387 (Raw.two 0xdc5c9f00 0x337f006f)
#guard displacement raw false false 0 == some (-256)
#guard displacement (edit raw) false false 0 == some 0
#guard displacement (raw.set! 1387 (Raw.two 0xdc5c9f00 0x337f006e)) false false 0 == none
#guard KVHead.opened 3 0 && !(KVHead.opened 3 1)
#guard KVHead.live 207 0 && !(KVHead.live 208 0)
#guard [0,1].all fun x => (expected x).count 1387 == 2-x && (expected x).count 3289 == x
theorem result :
    CausalK.branch .kv 0 2 1379 = some false ∧ CausalK.branch .kv 0 3 1379 = some true ∧
    CausalK.branch .kv 0 1 3281 = some true ∧ CausalK.branch .kv 1 1 3281 = some false ∧
    CausalK.branch .kv 0 0 801 = some false ∧ CausalK.branch .kv 0 0 2818 = some true ∧
    dec (2^32 + 12) = 2^32-244 ∧ ptr (2^32+256) 2 = 2^32-256 ∧
    addPair (2^64-4) 48 0 = 44 ∧ ((44 : Int)-256)%2^64 = 2^64-212 ∧
    row 0 255 3 3 = 191 ∧ row 1 255 3 3 = 127 ∧ row 2 255 3 3 = 63 := by decide +kernel
#print axioms _root_.result
""")

    def test_query_statistics(self):
        check_lean("""import Hcu.Check.QueryStats
open Hcu.Attention Hcu.Attention.QueryStats
def fragment := (Array.replicate 652 0).set! 651 (Raw.two 0xdc508100 0x50a0005)
def waveCond (s : Scalar.State) : Option Nat := do
  let z ← Scalar.alu 0xbf0d804e s
  let v ← Scalar.alu 0x858680c1 z
  let w ← Scalar.alu 0x88d8c106 v
  let x ← Scalar.alu 0x86ea587e w
  Scalar.pair64 x.regs 106
#guard request fragment upper false == some 256
#guard request (edit fragment) upper false == some 0
#guard request (fragment.set! 651 (Raw.two 0xdc508100 0x50b0005)) upper false == none
#guard waveCond (Scalar.entry 0 0) == some (2^64-1)
#guard waveCond (Scalar.entry 0 1) == some 0
#guard waveCond {regs := fun _ => none, spills := fun _ => none} == none
#guard Scalar.alu 0xbf800000 (Scalar.entry 0 0) |>.isNone
theorem result :
    row upper 255 = 127 ∧ row lower 255 = 63 ∧
    row ⟨true,false⟩ 16 = 128 ∧ row ⟨true,false⟩ 17 = 129 ∧
    WaveMachine.qLive 16 true false = true ∧ WaveMachine.qLive 17 true false = false ∧
    enabled ⟨true,false⟩ 0 = true ∧ enabled ⟨true,false⟩ 1 = false ∧
    enabled ⟨true,true⟩ 0 = false ∧
    pos 0 1 128 true = 1536 ∧ pos 0 1 128 false = 1028 ∧
    CausalPath.statGate (CausalPath.statOpen 0) 2527 2528 = true ∧
    CausalPath.statGate (CausalPath.statOpen 1) 2527 2528 = false ∧
    CausalPath.statGate (CausalPath.statOpen 1) 2527 2530 = true := by decide +kernel
#print axioms _root_.result
""")

    def test_normalization_lanes(self):
        check_lean("""import Hcu.Check.NormalPath
open Hcu.Attention.NormalPath
theorem result :
    offset 15 32 = 188 ∧ offset 15 16 = 124 ∧
    group (32,16) 15 = [15,47,31,63] ∧ group (32,32) 15 = [15,47,47,15] ∧
    gather Nat.add (32,16) (spike 15) 15 = 5 ∧
    gather Nat.add (32,32) (spike 15) 15 = 4 ∧
    inlineXor #[0x2a505090] 0 0x2a505000 = some 16 ∧
    inlineXor #[0x2a5050a0] 0 0x2a505000 = some 32 ∧
    inlineXor #[0x2a5050c0] 0 0x2a505000 = none ∧
    inlineXor #[0x2a505190] 0 0x2a505000 = none ∧
    selectors #[] = none ∧ operands #[] = false := by decide +kernel
#print axioms _root_.result
""")

    def test_visits_and_payload_protection(self):
        check_lean("""import Hcu.Check.WidePack
open Hcu.Attention
open Hcu.Attention.WidePack
def flow : Sync.Graph := #[.edge 1 1, .edge 2 2, .edge 3 3, .edge 4 4, .halt]
def r : Pack.Route := ⟨4,12,3,10,11,0,6,1,7⟩
def code : Raw.Code :=
  #[Pack.low r,Pack.upper r,0x80050001,Pack.join r,Raw.two 0xdc708000 0x7f0c02]
def b : Group := ⟨0,4,4,2,#[r]⟩
theorem result :
    Pack.Payload code r ∧
    row code b 0 r = true ∧ rejects code [b] = true ∧
    row code b 1 r = false ∧ valid code flow b = false ∧
    row (code.set! 2 0x7e140280) b 0 r = false ∧
    row (code.set! 2 0x807e0001) b 0 r = false ∧
    stable (code.set! 2 0x7e040280) 1 4 2 = false ∧
    linearIn flow 1 4 = true ∧
    linearIn (flow.set! 0 (.edge 1 3)) 1 4 = false ∧
    linearIn (flow.set! 4 (.edge 4 3)) 1 4 = false ∧
    offset 3 15 1 = 254 ∧ offset 2 7 0 = 120 := by
  exact ⟨Pack.payload (by decide +kernel),by decide +kernel⟩
#print axioms result
""")

    def test_shared_output_images(self):
        check_lean("""import Hcu.Check.OutputGrid
open Hcu.Attention OutputGrid
def atCell := flat 4096 fun h i j => some (BitVec.ofNat 16 (i*256+h*128+j))
def c : Raw.Code := #[Raw.two 0xdc708000 0x7f0c02]
def regs : DynamicChain.Wave StoreValue.Word :=
  fun lane pre reg _ => if lane = 5 ∧ reg = 12 then
    (if pre = [7,0] then 0x12345678 else 0x00020001) else 0
def hit (p : Nat) := p = 0
theorem result :
    atCell 4095 = none ∧ atCell 4096 = some 0 ∧ atCell 4097 = none ∧
    atCell (4096+254) = some 127 ∧ atCell (4096+256) = some 128 ∧
    atCell (4096+512) = some 256 ∧ atCell (4096+66046) = some 33023 ∧
    atCell (4096+66047) = none ∧ atCell (4096+66048) = none ∧
    FinalCell.read c hit regs 5 1 [9,0,7,0] = some 0x1234 ∧
    FinalCell.read c hit regs 5 0 [9,0,7,0] = some 0x5678 ∧
    FinalCell.read c hit regs 5 0 [7,0] = some 1 ∧
    FinalCell.read c hit regs 5 0 [9,7] = none := by
  have later : FinalCell.latest hit [9,0,7,0] = some (0,[7,0]) :=
    FinalCell.select (gap := [9]) rfl (by simp [hit])
  have early : FinalCell.latest hit [7,0] = some (0,[]) :=
    FinalCell.select (gap := [7]) rfl (by simp [hit])
  have absent : FinalCell.latest hit [9,7] = none := by simp [FinalCell.latest,hit]
  simp only [FinalCell.read,later,early,absent]
  decide +kernel
#print axioms result
""")

    def test_statistics_paths(self):
        check_lean("""import Hcu.Check.CausalStatistic
open Hcu.Attention CausalPath CausalChoice CausalStatistic
theorem result :
    statRoute 0 (-1) 1574 = some false ∧ statRoute 0 (-1) 1577 = some false ∧
    statRoute 0 (-1) 1583 = some true ∧ statRoute 0 (-1) 1592 = some false ∧
    statRoute 1 (-1) 1577 = some true ∧ statRoute 256 (-1) 1574 = some true ∧
    statRoute 0 0 1574 = some true ∧
    permitted .out 0 0 1616 1617 = true ∧ permitted .out 0 0 1616 1636 = false ∧
    permitted .out 0 1 1616 1636 = true ∧ permitted .out 1 1 1616 1636 = false ∧
    consistent 1557 1599 = false ∧ consistent 1599 1611 = true ∧
    consistent 1614 1635 = false ∧ consistent 1616 1636 = true ∧
    (CausalChoice.edits .out).length = 44 ∧ (branches .out).length = 9 ∧
    validate #[] #[] = false := by decide +kernel
#print axioms result
""")

    def test_statistics_address_and_fault(self):
        check_lean("""import Hcu.Check.CausalStatistic
open Hcu.Attention CausalStatistic WaveMachine
def env : Address.Env := fun r => match r with
  | 6 => 1
  | 35 => 128
  | 45 => 129
  | 52 => 0xfffffff0
  | _ => 0
theorem result :
    owner 63 = 207 ∧ block 63 = 2 ∧ block 64 = 1 ∧ owner 64 = 0 ∧
    owner 128 = 0 ∧ block 128 = 0 ∧
    lseBit 0 0 = true ∧ lseBit 0 1 = false ∧
    lseBit 0 16 = false ∧ doubleBit 0 16 = true ∧ doubleBit 0 32 = false ∧
    CausalTail.logical 0 0 = CausalTail.logical 0 16 ∧
    target 0xfffffff0 1 128 = 0x1000003f4 ∧
    Address.Holds env CausalStatistic.expect 0x1000003f4 ∧
    (∀ i, i < 129 → lseBit (block i) (owner i) = true) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,fun i hi => (writer hi).2.2.1⟩
  all_goals first | decide +kernel | unfold Address.Holds; decide +kernel
#print axioms result
""")

    def test_causal_tail(self):
        check_lean("""import Hcu.Check.CausalTail
open Hcu.Attention
open Hcu.Attention.CausalTail
def g : Sync.Graph := #[.edge 1 1, .edge 2 2, .edge 1 3, .halt]
def c : Raw.Code := #[0xbf800000, 0x7e060280, 0xbf800000, 0xbf810000]
def d : Dep := (0,3,322)
theorem result :
    Reaching c g d ∧
    valid (c.set! 2 0x7e840280) g d = false ∧
    valid (c.set! 1 (Raw.two 0xffd40040 0)) g d = false ∧
    valid (c.set! 1 (Raw.two 0xd9fe0000 0x40000000)) g d = false ∧
    valid (c.set! 1 0xbe800080) g (0,3,0) = false ∧
    valid c (g.set! 0 (.edge 1 3)) (1,3,322) = false ∧
    (∀ t, t < 256 → (enabled 0 t = true ↔ t = 0 ∨ t = 16 ∨ t = 32 ∨ t = 48)) ∧
    address 0xfffffff0 1 0 48 15 1 = 0x1000101ee ∧
    target 0xfffffff0 1 128 127 = 0x1000101ee ∧
    enabled 0 49 = false ∧ enabled 2 255 = true ∧
    halfWord 0x8123ffff 0 = 0xffff ∧ halfWord 0x8123ffff 1 = 0x8123 ∧
    guards #[] = false ∧ replay #[] = none := by
  exact ⟨reaching (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,fun _ => last,by decide +kernel⟩
#print axioms result
""")

    def test_gradient_slot_and_branch(self):
        check_lean("""import Hcu.Check.CausalGrad
open Hcu.Attention
open Hcu.Attention.CausalGrad
def fromSlot (dst v i : Nat) := (step v
    {file := (Array.range 576).map Address.Expr.reg}
    (0xd2890000+dst) (256+v+512*(128+i))).map (fun s => Address.src s dst)
def dq := site true 1
def dk := site false 2
def dv := site false 3
def prog : Raw.Code := #[saveSlot 238 49 12,saveSlot 238 50 13,saveSlot 213 49 8]
theorem result :
    fromSlot 4 238 53 = some (slot 53) ∧ fromSlot 4 238 64 = none ∧
    safe true prog 0 561 = false ∧ safe true prog 1 561 = true ∧
    safe true prog 2 561 = true ∧ safe false prog 2 561 = false ∧
    defines true (2,3504,90) 1589 = true ∧ defines true (2,3504,90) 783 = false ∧
    stride dk = 48 ∧ stride dv = 50 ∧ first dk + 1 = first dv ∧
    localRow dq 255 = 127 ∧ localRow dv 255 = 63 ∧
    slotAddress dq 0 1 0 255 15 1 = 65534 ∧
    slotAddress dk 0 1 128 48 15 1 = 66046 ∧
    slotAddress dv 0xfffffff0 1 128 48 15 1 = 0x1000101ee ∧
    guards #[] true = false ∧ guards #[] false = false := by decide +kernel
#print axioms result
""")

    def test_gradient_grid(self):
        check_lean("""import Hcu.Check.CausalGrid
open Hcu.Attention
open Hcu.Attention.CausalGrid
def g : Sync.Graph := #[.edge 1 3, .barrier 2, .edge 2 3, .halt]
def w : Write := ⟨1,1,false,false,48,15,1⟩
theorem result :
    (∀ xs, WidePack.Arrive g 1 xs → ∀ j ∈ xs, j < 2) ∧
    separated (g.set! 2 (.edge 1 3)) 2 = false ∧
    separated (g.set! 2 (.barrier 0)) 2 = false ∧
    owner false false 1 64 127 = w ∧
    last false false 1 64 127 = {w with alt := true} ∧
    (last false true 1 127 0).alt = true ∧
    (last false true 1 63 0).alt = false ∧
    (last true false 1 127 0).alt = false ∧
    (last true false 1 128 0).alt = true ∧
    loc false 0 w = 33278 ∧ loc false 0 {w with alt := true} = 33278 ∧
    loc true 0 (last true false 1 128 127) = 66046 ∧
    run #[] false true 0 = none ∧ accepts #[] true = false ∧
    scalar #[] 0xbf800000 = none := by
  exact ⟨fun _ p => noReturn (by decide +kernel) p (by decide), by decide +kernel⟩
#print axioms result
""")

    def test_latest_dynamic_gradient(self):
        check_lean("""import Hcu.Check.FinalCell
open Hcu.Attention
open Hcu.Attention.FinalCell
def aliasPC (i : Nat) := i = 10 ∨ i = 15
def image : Raw.Code := (Array.replicate 16 0).set! 15 (Raw.two 0xdc708000 0x7f0d01)
def data : DynamicChain.Wave (BitVec 32) :=
  fun lane pre r _ => if lane = 4 ∧ r = 13 ∧ pre = [10,0] then 0xcafe0001 else 0xdead0002
theorem result :
    latest aliasPC [21,15,10,0] = some (15,[10,0]) ∧
    latest aliasPC [21,10,15,0] = some (10,[15,0]) ∧
    latest aliasPC [21,15,10,15,0] = some (15,[10,15,0]) ∧
    latest aliasPC [21,11,0] = none ∧
    read image aliasPC data 4 1 [21,15,10,0] = some 0xcafe ∧
    read image aliasPC data 4 1 [21,15,10,15,0] = some 0xdead ∧
    read image aliasPC data 4 0 [21,15,10,0] = some 1 := by
  simp [FinalCell.read,latest,aliasPC]
  decide +kernel
#print axioms result
""")

    def test_mask_gate_reaching_definitions(self):
        check_lean("""import Hcu.Check.MaskGate
open Hcu.Attention
open Hcu.Attention.MaskGate
def seq : Sync.Graph := #[.edge 1 1,.edge 2 2,.edge 3 3,.edge 4 4,.halt]
def c : Raw.Code := #[CausalGrad.cmp 0 37 66,0xbf800000,0xbe810080,0xbe822000,0xbf810000]
def l : Reconverge.Labels := #[.full,.free,.free,.full,.free]
def d : Site := ⟨0,37,66,2,4,.direct 0⟩
def file : Raw.Code := #[CausalGrad.saveSlot 238 49 12,CausalGrad.saveSlot 238 50 13,
  CausalGrad.loadSlot 238 49 6,0xbf800000,0xbf810000]
theorem result :
    check l .out c seq d 0 = true ∧ check l .out c seq d 1 = false ∧
    check l .out (c.set! 2 0xbe800080) seq d 0 = false ∧
    check l .out (c.set! 2 0xbe800080) seq d 1 = true ∧
    check (l.set! 3 .free) .out c seq d 0 = false ∧
    check (l.set! 0 .free) .out c seq d 0 = false ∧
    check l .out c (seq.set! 1 (.edge 2 4)) d 0 = false ∧
    link .dq file seq (0,2,561) = true ∧
    link .dq (file.set! 1 (CausalGrad.saveSlot 238 49 13)) seq (0,2,561) = false ∧
    link .dq (file.set! 1 (CausalGrad.saveSlot 237 49 13)) seq (0,2,561) = true ∧
    compare (fun _ _ => 0) (fun _ _ => 0xffffffff) 0 [] 0 0 = true ∧
    compare (fun _ _ => 0x80000000) (fun _ _ => 0) 0 [] 0 0 = false ∧
    compare (fun _ _ => 129) (fun _ _ => 129) 0 [] 0 0 = false := by
  decide +kernel
#print axioms result
""")

    def test_dynamic_row_operands(self):
        check_lean("""import Hcu.Check.MaskOperands
open Hcu.Attention
open Hcu.Attention.MaskOperands
def labels : Reconverge.Labels := #[.full, .full, .full, .full, .full, .full]
def graph : Sync.Graph := #[.edge 1 1, .edge 2 2, .edge 3 3, .edge 4 4, .edge 5 5, .halt]
def words : Raw.Code := #[0xbea20007,0x2604008f,0x20020082,0x260602b0,0x28840503,0xbf810000]
def tree : Tree := .two 4 322 .merge (.one 3 259 .high (.one 2 257 .shr (.entry 256 .thread)))
  (.one 1 258 .low (.entry 256 .thread))
theorem result :
    valid labels .out words graph 5 tree = true ∧
    valid (labels.set! 1 .free) .out words graph 5 tree = false ∧
    valid labels .out (words.set! 2 0x20020083) graph 5 tree = false ∧
    valid labels .out words (graph.set! 0 (.edge 1 2)) 5 tree = false ∧
    valid labels .out words graph 5 (.cut 322 .length) = false ∧
    value 0 207 tree = 63 ∧
    single .kv 560 46 .save = some (Raw.two 0xd28a00d5 0x1602e) ∧
    single .kv 67 562 .load = some (Raw.two 0xd2890043 0x165d5) ∧
    single .dq 262 262 (.upper 65) = none ∧
    value 0 0 (left .dq 3) = 1 ∧ value 1 0 (left .kv 3) = 65 ∧
    value 0 0 (left .out 0) = 1 ∧ value 2 0 (left .out 0) = 129 ∧
    bit 64 3 0 = false ∧ bit 0 3 0 = true ∧ bit 0 3 1 = false ∧
    logical .dq 3 0 48 = 192 ∧ logical .kv 3 0 1 = 129 := by
  decide +kernel
#print axioms result
""")

    def test_store_exec_window(self):
        check_lean("""import Hcu.Check.StoreMask
open Hcu.Attention
open Hcu.Attention.StoreMask
def graph : Sync.Graph := #[.edge 1 1, .edge 2 4, .edge 3 3, .edge 4 4, .halt]
def code : Raw.Code := #[0xbf800000,0xbf880002,0x80050001,0xdc708000,0xbf810000]
theorem result :
    span code graph 1 3 = true ∧ span code graph 3 3 = false ∧
    span (code.set! 2 0xbefe0106) graph 1 3 = false ∧
    span (code.set! 2 0xbe802000) graph 1 3 = false ∧
    span code (graph.set! 0 (.edge 1 3)) 1 3 = false ∧
    span code (graph.set! 1 (.edge 2 3)) 1 3 = false ∧
    check #[] .out [] = false := by decide +kernel
#print axioms result
""")

    def test_output_half_trace_edges_and_store_log(self):
        check_lean("""import Hcu.Check.StoreCell
open Hcu.Attention
open Hcu.Attention.StoreCell
def g : Sync.Graph := #[.edge 1 3, .barrier 2, .edge 1 3, .halt]
def code : Raw.Code := #[0xdc708000,0xbf8a0000,0xdc708010,0xbf810000]
def start := Entry.start 0 0
def sent : Entry.State := {start with pc := 1, log := [(0,.lost)]}
def moved : Entry.State := {sent with pc := 2}
def repeated : Entry.State := {moved with pc := 1, log := [(2,.lost),(0,.lost)]}
def w := CausalGrid.last false false 1 64 127
theorem result :
    Entry.validStep code g start sent = true ∧
    Entry.validStep code g start {sent with pc := 2} = false ∧
    Entry.validStep code g start {sent with log := []} = false ∧
    Entry.validStep code g sent moved = true ∧
    Entry.validStep code g sent {moved with pc := 3} = false ∧
    Entry.validStep code g moved repeated = true ∧
    Entry.validStep code g moved {repeated with log := repeated.log.reverse} = false ∧
    Entry.validStep code g moved {repeated with log := (2,.lost)::repeated.log} = false ∧
    CausalGrid.loc false 0 w = 33278 ∧ w.alt = true ∧ w.half = 1 ∧
    halfword (if w.alt then 0xabcd1234 else 0x1234abcd) w.half = 0xabcd ∧
    halfword 0xabcd1234 0 ≠ halfword 0xabcd1234 w.half ∧
    halfword 0x1234abcd w.half ≠ halfword 0xabcd1234 w.half := by
  decide +kernel
#print axioms result
""")

    def test_visit_observation(self):
        from pathlib import Path
        fields = Path(__file__).with_name("kv_visit.txt").read_text().split()
        obs = {k: int(v) for k, v in (field.split("=") for field in fields)}
        self.assertEqual(obs, dict(trials=128, waves=128 * 16, failed=0, words=128 * 129 * 128,
                                   bad=0, middle=128 * 64 * 128, stale=0, outside=0))

    def test_causal_visits_and_decisions(self):
        check_lean("""import Hcu.Check.CausalChoice
open Hcu.Attention
open Hcu.Attention.CausalChoice
open Hcu.Attention.CausalPath
def g : Sync.Graph := #[.edge 1 2, .edge 1 2, .halt]
def f := (Array.replicate 104 Raw.radix).set! 1 0xffffffff
def q := (Array.replicate 104 Raw.radix).set! 4 129
theorem result :
    (∃ j ys, Walk g .out 0 0 j ys ∧ g[j]? = some .halt) ∧
    search g .out 0 0 1 0 = false ∧
    allowed .kv 0 true 3923 = false ∧
    flow .dq 0 true 0 1678 = false ∧
    flow .dq 0 true 1750 1678 = false ∧
    flow .dq 0 true 1678 1680 = false ∧
    flow .dq 0 true 1678 1679 = true ∧
    flow .dq 0 false 1645 1750 = true ∧
    flow .dq 0 false 1645 1646 = false ∧
    permitted .kv 1 3 545 743 = true ∧
    permitted .kv 1 3 545 546 = false ∧
    permitted .kv 1 3 744 2026 = false ∧
    permitted .kv 0 3 3688 3907 = true ∧
    permitted .kv 0 3 3688 3689 = false ∧
    permitted .kv 1 3 3688 3689 = true ∧
    active .out 0 0 0 = true ∧ active .out 0 0 1 = false ∧
    active .dq 3 0 0 = false ∧ active .dq 2 0 0 = true ∧
    active .dq 2 0 1 = false ∧ active .kv 2 1 3 = true ∧
    (step f 0xb7010001).bind (fun t => CausalGrid.get t 1 0) = some 0 ∧
    (step q 0x81818004).bind (fun t => CausalGrid.get t 1 0) = some 129 ∧
    cmp #[0xbf028001] 0 f = some false ∧
    cmp #[0xbf058001] 0 f = some true ∧
    cmp #[0xbf060001] 0 f = none ∧
    step q 0xbf800000 = none ∧ taken #[] .dq 0 511 = none := by
  exact ⟨found (fuel := 2) (by decide +kernel) .start,by decide +kernel⟩
#print axioms result
""")

    def test_wave_interleaving(self):
        check_lean("""import Hcu.Check.BarrierFault
open Hcu.Attention
open Hcu.Attention.WaveMachine
def toy : Launch := ⟨#[0x80000101,0xbf8a0000,0xbf810000],
  #[.edge 1 1,.barrier 2,.halt],.out,0⟩
def partialWork := single toy entry 2 1
def atBarrier : State := fun _ => ⟨0,1,[0]⟩
def endWork : State := fun w => advancePC toy (atBarrier w) 2
theorem result :
    WaveMachine.Step toy entry partialWork ∧
    (partialWork 2).pc = 1 ∧ (partialWork 3).pc = 0 ∧
    sync toy (partialWork 2).pc = true ∧
    (¬ ∃ p, ∀ w, (partialWork w).pc = p) ∧
    WaveMachine.Step toy atBarrier endWork ∧
    Finished toy endWork ∧ (∀ s, ¬ WaveMachine.Step toy endWork s) := by
  have done : Finished toy endWork := fun _ => rfl
  refine ⟨.work 2 1 ⟨_,rfl,.inl rfl,rfl⟩ rfl,rfl,rfl,rfl,?_,
    .release 1 (fun _ => 2) rfl (fun _ => rfl) (fun _ => ⟨_,rfl,rfl,rfl⟩),done,
    fun _ => stopped done⟩
  rintro ⟨p,h⟩
  have bad : (1:Nat) = 0 := (h 2).trans (h 3).symm
  contradiction
#print axioms _root_.result
""")

    def test_divergent_barrier(self):
        check_lean("""import Hcu.Check.BarrierFault
open Hcu.Attention.BarrierFault
open Hcu.Attention
theorem result :
    pc .out = 1640 ∧ pc .dq = 3511 ∧ pc .kv = 3694 ∧
    (∀ w : Fin 4, CausalPath.active .dq (arm .dq) 0 w = decide (w = 0)) ∧
    check #[] .out = false ∧ check #[] .dq = false ∧ check #[] .kv = false ∧
    (edit (Array.replicate 1641 0xbf800000) .out)[1640]? = some 0xbf8a0000 ∧
    (edit (Array.replicate 1641 0xbf800000) .out)[1639]? = some 0xbf800000 := by
  decide +kernel
#print axioms _root_.result
""")

    def test_causal_loop_certificate(self):
        check_lean("""import Hcu.Check.CausalK
open Hcu.Attention
open Hcu.Attention.CausalK
def c : Raw.Code := #[0xbf800000,0xffd40000,0xbf8a0000,0xbf810000]
def g : Sync.Graph := #[.edge 1 1, .edge 2 2, .barrier 3, .halt]
def l := propose c g .out 2
theorem result :
    CausalK.valid c g .out 2 l #[1,2] = true ∧
    progress g .out 2 l = true ∧
    CausalK.valid c g .out 2 l #[2,1] = false ∧
    CausalK.valid c g .out 2 l #[1] = false ∧
    CausalK.valid c g .out 2 (l.set! 2 (some 0)) #[1,2] = false ∧
    CausalK.valid c (g.set! 0 (.edge 0 1)) .out 2 l #[1,2] = false ∧
    tick .dq 2 1971 = 0 ∧ tick .kv 2 2984 = 3 ∧
    bits .kv 1 1 1077 = some false ∧ bits .kv 1 2 1077 = some true ∧
    bits .dq 0 1 1323 = some true ∧ bits .dq 0 1 1421 = some false ∧
    bits .out 0 1 1155 = some true ∧ bits .out 0 0 1413 = some true ∧
    rank .kv 1 1704 < rank .kv 1 1074 ∧ rank .dq 1 1576 < rank .dq 1 790 ∧
    totals .out 0 = (192,40) ∧ totals .out 2 = (64,14) ∧
    counts c [1,2,1] = (2,1) := by decide +kernel
#print axioms result
""")

    def test_causal_reaching_definitions(self):
        check_lean("""import Hcu.Check.CausalSource
open Hcu.Attention
open Hcu.Attention.CausalSource
def g : Sync.Graph := #[.edge 1 1, .edge 2 2, .edge 3 4, .edge 4 4, .halt]
def l := Array.replicate 5 Reconverge.Fact.full
def c : Raw.Code := #[0xbf800000,0x7e0a0280,0xbf800000,0xbf800000,0xbf810000]
def d := fixed 4 5 1 1
def unsafeEdge := g.set! 0 (.edge 1 4)
#guard check l (parents g) c d
#guard !check l (parents g) (c.set! 3 0x7e0a0280) d
#guard check l (parents g) (c.set! 3 0x7e0c0280) d
#guard !check l (parents g) (c.set! 3 0xffffffff) d
#guard !check l (parents unsafeEdge) c d
#guard !check (l.set! 1 .free) (parents g) c d
theorem result :
    covers (parents g) g = true ∧
    covers ((parents g).set! 4 [2]) g = false ∧
    scratchOK #[0xbe800104] 0 = true ∧ scratchOK #[0xbe840180] 0 = false ∧
    scratchOK #[0xbefe0180] 0 = false ∧
    masks true true = (true,false,true) ∧ masks true false = (true,true,true) ∧
    (∀ old packet u, run c true old packet u 5 = 0) ∧
    (∀ old packet u, run c false old packet u 20 = packet 20) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,fun old packet u => value (r := 5) (by decide)
    (by decide) c true old packet u,fun old packet u => value (r := 20) (by decide)
    (by decide) c false old packet u⟩
  all_goals decide +kernel
#print axioms result
""")

    def test_nonlinear_delivery_without_digests(self):
        check_lean("""import Hcu.Check.CausalFlow
open Hcu.Attention
open Hcu.Attention.Raw Hcu.Attention.CausalFlow
-- Deliberately small register layout, independent of any archive.
-- v4 = fma(v6,v8,v10), v5 = exp2(v4), v16..19 = MMAC, v12 = load.
-- v20 = v16 - v12, v21 = v20 * v5. Four identical packed halves.
def c : Code := #[two 0xd3934004 (0x18000000 + triplet 6 8 10),0x7e0a4104,
    two 0xffd40010 (triplet 0 2 16),two 0xdc508000 0x0c7f0000,
    binary 0x04000000 20 16 12,binary 0x0a000000 21 20 5,0xbf800000,
    packWord true 24 21 21,packWord true 25 21 21,
    two 0xffd40020 (triplet 24 26 32),0xbf810000]
def f : Flow := ⟨7,24,0,21,0,6,8,10,4,1,4,5,4,16,12,20,5,20,5,21,2,3⟩
def fs : List Flow := [f,{f with half := 1},{f with pack := 8, dst := 25},
    {f with pack := 8,dst := 25,half := 1}]
def qs : List Chain := [⟨1,false,16,[⟨2,16,0,2,16,0,0,0,0,0,0,0⟩]⟩,
    ⟨1,true,32,[⟨9,32,24,26,32,7,8,0,0,0,0,0⟩]⟩]
def l := Array.replicate c.size Reconverge.Fact.full
#guard CausalFlow.accepts c qs fs l
#guard CausalFlow.rejects c qs fs
#guard !CausalFlow.accepts (reverseSub c f) qs fs l
#guard !CausalFlow.accepts (reverseSub c f) qs (fs.map swapped) l
#guard !CausalFlow.accepts (c.set! 6 0x7e2a0280) qs fs l
#guard CausalFlow.accepts (c.set! 6 0x7e2c0280) qs fs l
#guard !CausalFlow.accepts c qs fs.tail l
#guard !CausalFlow.accepts c qs fs (l.set! 4 .free)
def mm := #[two 0xffd00070 (triplet 14 4 112)]
theorem result :
    decodes (reverseSub c f) 4 20 2 (.sub 12 16) = true ∧
    decodes (reverseSub c f) 4 20 2 (.sub 16 12) = false ∧
    CausalSource.preserved mm 0 (256+111) = true ∧
    (∀ i : Fin 4, CausalSource.preserved mm 0 (256+112+i.val) = false) ∧
    CausalSource.preserved mm 0 (256+116) = true ∧
    CausalSource.preserved #[two 0xe0551000 0x1c04004e] 0 334 = true ∧
    CausalSource.preserved #[two 0xe0541000 0x1c04004e] 0 334 = false ∧
    (∀ a b : Int, a ≠ b → (a-b)*1 ≠ (b-a)*1) := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,fun _ _ h => sign h⟩
#print axioms result
""")

    def test_guarded_packet(self):
        check_lean("""import Hcu.Check.CausalSource
open Hcu.Attention Hcu.Attention.Raw Hcu.Attention.CausalSource
-- New 43-instruction window. Six two-word shifts make the true EXECZ
-- target the restore, despite differing PC and dword offsets.
def p : Gate := ⟨0,4,2,2,31,32⟩
def c : Code := #[two 0xd0c40000 0x2401f,0xbe822000,0xbf88002e] ++
    Array.replicate 6 (two 0xd28f0004 0x20881) ++ Array.replicate 30 0xbf800000 ++
    #[two 0xdc5c8000 0x047f0002,two 0xdc5c8040 0x087f0002,0x87fe027e,0xbf810000]
def ok (c : Code) (q : Gate) := (Sync.graph c).any (fun g => guarded c g q)
#guard ok c p
#guard !ok c {p with saved := 4}
#guard !ok c {p with address := 4}
#guard !ok (c.set! 2 0xbf88002d) p
#guard !ok (c.set! 13 0xbe820180) p
#guard !ok (c.set! 39 (two 0xdc5c8000 0x057f0002)) p
#guard !ok (c.set! 40 (two 0xdc5c8000 0x087f0002)) p
#guard !ok (c.set! 41 0x87fe047e) p
#guard ok (c.set! 14 0x7e0a0280) p
theorem result :
    allowedLoad (.guarded p) 38 = false ∧
    allowedLoad (.guarded p) 39 = true ∧
    allowedLoad (.guarded p) 40 = true ∧
    allowedLoad (.guarded p) 41 = false ∧
    (∀ g, guarded c g p = true → Short c g p) := by
  exact ⟨by decide,by decide,by decide,by decide,fun _ h => short h⟩
#print axioms result
""")

    def test_dynamic_mmac_chain(self):
        check_lean("""import Hcu.Check.DynamicChain
open Hcu.Attention Hcu.Attention.Raw Hcu.Attention.DynamicChain
def a : Step := ⟨0,8,0,2,4,0,0,0,0,0,0,0⟩
def b : Step := ⟨2,12,16,18,8,0,0,0,0,0,0,0⟩
def c : Code := #[two 0xffd40008 (triplet 0 2 4),0xbf800000,
                  two 0xffd4000c (triplet 16 18 8)]
def l := Array.replicate 3 Reconverge.Fact.full
def q : Chain := ⟨2,false,4,[a,b]⟩
def v : Wave Int := fun lane xs reg half => (lane+reg+half+xs.length : Nat)
def es : List Visit := [(a,[]),(b,[1,0])]
def pickFirst (c : Int) (xs : List (Int × Int)) := c*10 + xs.head!.1
theorem result :
    DynamicChain.accepts c true l [q] = true ∧
    DynamicChain.rejects c true l [q] = true ∧
    DynamicChain.accepts c false l [q] = false ∧
    DynamicChain.accepts c true l [{q with seed := 8}] = false ∧
    DynamicChain.accepts c true (l.set! 0 .free) [q] = false ∧
    DynamicChain.accepts c true l [{q with steps := []}] = false ∧
    (stream v 0 0 es).length = 32 ∧
    es.foldl (issueAt v pickFirst 0 0) 1 = 118 ∧
    es.reverse.foldl (issueAt v pickFirst 0 0) 1 = 280 ∧
    (∀ init, es.foldl (issueAt v exactMac 0 0) init =
     init + ((stream v 0 0 es).map fun p => p.1*p.2).sum) := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,count v 0 0 es,by decide +kernel,
    by decide +kernel,exactStream v 0 0 es⟩
#print axioms result
""")

    def test_accumulator_backtrace(self):
        check_lean("""import Hcu.Check.Accumulator
open Hcu.Attention Hcu.Attention.Raw Hcu.Attention.Accumulator
def a : Step := ⟨4,8,0,2,4,0,0,0,0,0,0,0⟩
def b : Step := ⟨7,12,16,18,4,0,0,0,0,0,0,0⟩
def first : Chain := ⟨1,true,4,[a]⟩
def second : Chain := ⟨1,true,4,[b]⟩
def l := Array.replicate 9 Reconverge.Fact.full
def c : Code := #[0xbe880080,0xbe890008,0x7e087008,0x7e0c7104,
    two 0xffd40008 (triplet 0 2 4),two 0xd3954004 (0x18000000+264+512*270),
    0x7e0c710a,two 0xffd4000c (triplet 16 18 4),0xbf810000]
def validate (z : Code) := Accumulator.accepts z l .ordinary [first,second]
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
-- Hash set operations require the evaluator. Keep the decoder and
-- paired-branch checks as kernel reductions.
#guard validate c && Accumulator.rejects c l .ordinary [first,second]
#guard !validate (c.set! 0 0xbe880081)
#guard !validate (c.set! 1 0xbe890007)
#guard !validate (c.set! 3 0xbf800000)
#guard !validate (c.set! 5 (two 0xd3954004 (0x18000000+304+512*270)))
#guard !Accumulator.accepts c l .ordinary [second]
#guard !Accumulator.accepts c l .ordinary [first,{second with transposed := false}]
#guard !Accumulator.accepts c (l.set! 2 .free) .ordinary [first,second]
theorem result :
    decode c l 0 8 = .zero ∧ decode c l 2 261 = .copy 9 ∧
    decode c l 5 261 = .scale 265 271 ∧ decode c l 6 263 = .copy 267 ∧
    mark .query 3311 3427 false = true ∧ mark .query 3310 3311 true = true ∧
    allowed .query 3213 3310 true = false ∧ allowed .query 3309 3310 true = true ∧
    allowed .ordinary 3213 3310 true = true := by decide +kernel
#print axioms result
""")

    def test_store_recurrence(self):
        check_lean("""import Hcu.Check.StoreValue
open Hcu.Attention Hcu.Attention.Raw Hcu.Attention.StoreValue
def rs : Code := #[0xbe8001c1,0xbf850001,0xbe800180,0x86807e00,
    0xbf840001,0xbf800000,0xbf810000]
def labels := Array.replicate 7 Reconverge.Fact.full
def passes (z : Code) := (Sync.graph z).any fun g => gate z g labels 1 3 6
def muls : Code := #[mulWord 5 33 9,0xbf800000,0x7e00a705,0xbf810000]
def ops : Ops Nat := ⟨fun _ _ _ => 0,id,Nat.sub,fun x y => 10*x+y,id⟩
def expr (left : Bool) : List Accumulator.Event := [.scale [] 260 left]
def interp (left : Bool) := Accumulator.value (fun _ _ _ _ => 7)
  (fun _ _ => 0) ops (fun _ _ => 0) 3 0 (expr left)
theorem result :
    passes rs = true ∧ passes (rs.set! 0 0xbe800180) = false ∧
    passes (rs.set! 3 0xbf800000) = false ∧
    Accumulator.mark (.norm 1 3 6) 4 6 false = true ∧
    Accumulator.mark (.norm 1 3 6) 3 4 true = true ∧
    Accumulator.allowed (.norm 1 3 6) 1 3 true = false ∧
    Accumulator.allowed (.norm 1 3 6) 2 3 true = true ∧
    site muls ⟨2,5⟩ = 0 ∧ src muls ⟨2,5⟩ = 9 ∧ factor muls ⟨2,5⟩ = 33 ∧
    site muls ⟨2,6⟩ = 2 ∧ history 9 [8,7,6,5,4] 6 = [5,4] ∧
    interp false = 37 ∧ interp true = 73 ∧
    Accumulator.decode #[0x0a10291d] labels 0 264 = .scale 276 285 ∧
    Accumulator.decode #[two 0xd2890004 0x137ee] labels 0 260 = .copy 260 := by
  decide +kernel
#print axioms result
""")
