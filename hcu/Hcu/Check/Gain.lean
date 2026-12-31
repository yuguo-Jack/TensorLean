import Hcu.Check.KBias

namespace Hcu.Attention.Gain
open Raw CausalSource WidePack CausalFlow

-- These are proposed instruction sites. Every scalar path, both operands
-- of the packed move and the selected FMA input are checked below.
structure Route where
  issue : Nat
  drain : Nat
  copy : Nat
  broadcast : Nat
  reg : Nat
  dst : Nat

def route (query alt : Bool) : Route :=
  if query then ⟨21,35,if alt then 2679 else 789,if alt then 2924 else 1034,80,9⟩
  else ⟨24,29,if alt then 2972 else 1070,if alt then 3153 else 1252,88,if alt then 183 else 180⟩

-- SOP1 s_or_saveexec_b64 s[d:d+1], s[d:d+1] updates EXEC,
-- SCC and that pair. Only ordinary SGPRs outside it are preserved.
def save (c : Code) (i d : Nat) :=
  d < 104 && d%2 == 0 && c[i]? == some (0xbe802100+65537*d)

def stable (c : Code) (i r : Nat) :=
  let d := fst c i % 256
  Iteration.stable c i r || (r < 104 && save c i d && (r < d || d+2 ≤ r))

def link (c : Code) (p : Pred) (a b r : Nat) :=
  let seen := demand p (fixed b 0 0 a)
  seen.contains b && !seen.contains 0 && seen.toList.all fun j =>
    (pred p j).all fun i => i == a || (seen.contains i && stable c i r)

def linear (g : Sync.Graph) (hi : Nat) :=
  (List.range g.size).all fun i =>
    Exec.Targets (fun j => decide (hi < j ∨ j = i+1)) g[i]!

-- All outstanding scalar reads of this location's destination have
-- been excluded. Intervening scalar loads only read the kernarg pair.
def other (c : Code) (i r : Nat) :=
  let w := fst c i
  let d := w/64%128
  (List.range 5).any fun n =>
    c[i]? == some (two (0xc0020002+262144*n+64*d) (snd c i)) &&
    d+2^n ≤ 104 && (d+2^n ≤ 4 || 6 ≤ d) && (d+2^n ≤ r || r < d)

def batch (c : Code) (a b r off : Nat) :=
  6 ≤ r && r < 104 && off < 2^20 && off%4 == 0 && a < b &&
    c[a]? == some (two (0xc0020002+64*r) off) && c[b]? == some 0xbf8cc07f &&
    (List.range a).all (fun i => stable c i 4 && stable c i 5 && stable c i r) &&
    (List.range' (a+1) (b-a-1)).all (fun i => other c i r)

def group (c : Code) (g : Sync.Graph) (p : Pred) (l : Reconverge.Labels) (off : Nat) (u : Route) :=
  linear g u.drain && batch c u.issue u.drain u.reg off &&
    u.reg+1 < 104 && u.reg%2 == 0 && u.dst < 255 &&
    c[u.copy]? == some (0xbe800000+65536*(u.reg+1)+u.reg) &&
    c[u.broadcast]? == some (0x7e007000+131072*u.dst+u.reg) &&
    decide (Reconverge.label l u.broadcast = .full) &&
    link c p u.drain u.copy u.reg && link c p u.drain u.broadcast u.reg &&
    link c p u.copy u.broadcast (u.reg+1)

def feeds (c : Code) (p : Pred) (l : Reconverge.Labels) (u : Route) (f : Flow) :=
  (f.gain == u.dst || f.gain == u.dst+1) &&
    check l p c (fixed f.affine f.gain 1 u.broadcast) &&
    decodes c f.affine f.z 2 (.fma f.score f.gain f.bias) &&
    decide (Reconverge.label l f.affine = .full)

def accepts (c : Code) (l : Reconverge.Labels) (fs : List Flow) (query : Bool) (off := 0xdc) :=
  (Sync.graph c).any fun g =>
    let p := parents g
    CausalSource.covers p g && [false,true].all (fun b => group c g p l off (route query b)) &&
      fs.all (fun f => [false,true].any fun b => feeds c p l (route query b) f)

variable {c : Code} {g : Sync.Graph} {p : Pred} {a b r i off : Nat} {xs : Hist}
    {l : Reconverge.Labels} {α : Type} {v : CausalFlow.State α} {sg : Hist → Nat → Nat}
    {imm : Nat → α} {arg : Nat → Nat} {o : Ops α}

-- A prefix ending at the selected wait cannot have any extra incoming edge.
theorem prefixPath (ok : linear g b = true) (tr : Arrive g i xs) (hi : i ≤ b) :
    xs = (List.range i).reverse := by
  simp only [linear,List.all_eq_true,List.mem_range] at ok
  induction tr with
  | start => rfl
  | @next j k n ys prev node edge ih =>
    obtain ⟨lt,eq⟩ := getElem?_eq_some_iff.mp node
    have h := ok j lt
    rw [getElem!_pos g j lt,eq] at h
    have step : b < k ∨ k = j+1 := by
      cases n with
      | halt => contradiction
      | barrier u => change k = u at edge; subst k; exact of_decide_eq_true h
      | edge u z =>
        change k = u ∨ k = z at edge
        simp only [Exec.Targets,Bool.and_eq_true,decide_eq_true_eq] at h
        rcases edge with rfl|rfl
        · exact h.1
        · exact h.2
    rw [step.resolve_left (by omega),List.range_succ,List.reverse_append,ih (by omega)]
    rfl

-- Independent of a particular register trace. A loop backedge can
-- re-enter the slice if all paths retain this value.
theorem transport (cover : Covers p g) (ok : link c p a b r = true) (tr : Arrive g b xs)
    (sg : Hist → Nat → Nat) (keep : ∀ i y, Arrive g i y → stable c i r = true → sg (i::y) r = sg y r) :
    ∃ y, Arrive g a y ∧ sg xs r = sg (a::y) r := by
  let seen := demand p (fixed b 0 0 a)
  change (seen.contains b && !seen.contains 0 && seen.toList.all fun j =>
    (pred p j).all fun i => i == a || (seen.contains i && stable c i r)) = true at ok
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true,
    Std.HashSet.mem_toList,Std.HashSet.contains_iff_mem,beq_iff_eq] at ok
  suffices aux : ∀ i y, Arrive g i y → i ∈ seen → ∃ z, Arrive g a z ∧ sg y r = sg (a::z) r from
    aux _ _ tr ok.1.1
  intro i y walk
  induction walk with
  | start =>
    intro mem
    have absent := ok.1.2
    rw [Std.HashSet.contains_iff_mem.mpr mem] at absent
    contradiction
  | @next j k n z path node edge ih =>
    intro hit
    rcases ok.2 k hit j (cover j k n node edge) with rfl|⟨mem,safe⟩
    · exact ⟨z,path,rfl⟩
    obtain ⟨u,t,eq⟩ := ih mem
    exact ⟨u,t,(keep _ _ path safe).trans eq⟩

-- The input array maps byte offsets from the initial s[4:5] pair to
-- words in the immutable kernarg segment. Only the load batch and
-- LGKM(0) need a memory premise. Copies are checked separately.
structure Machine (c : Code) (g : Sync.Graph) (v : CausalFlow.State α)
    (sg : Hist → Nat → Nat) (imm : Nat → α) (arg : Nat → Nat) : Prop where
  frame : ∀ r i y, Arrive g i y → stable c i r = true → sg (i::y) r = sg y r
  retire : ∀ a b r off, batch c a b r off = true → Arrive g b (List.range b).reverse →
    sg (List.range a).reverse 4 = sg [] 4 → sg (List.range a).reverse 5 = sg [] 5 →
    sg (b::(List.range b).reverse) r = arg off
  copy : ∀ i y d r, d < 104 → r < 104 → Arrive g i y →
    c[i]? = some (0xbe800000+65536*d+r) → sg (i::y) d = sg y r
  move : ∀ i y d r k, d < 255 → r+1 < 104 → r%2 = 0 → k < 2 →
    Arrive g i y → Needs g i c → c[i]? = some (0x7e007000+131072*d+r) →
    v (i::y) (d+k) 2 = imm (sg y (r+k))

theorem initial (mach : Machine c g v sg imm arg) (tr : Arrive g b (List.range b).reverse)
    (hi : a < b) (safe : ∀ i < a, stable c i r = true) :
    sg (List.range a).reverse r = sg [] r := by
  suffices aux : ∀ n ≤ a, sg (List.range n).reverse r = sg [] r from aux _ (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro; rfl
  | succ n ih =>
    intro hn
    have arr : Arrive g n (List.range n).reverse := by
      apply earlier tr (a:=((List.range (b-(n+1))).map (fun x => n+1+x)).reverse)
      conv => lhs; rw [show b = n+1+(b-(n+1)) by omega,List.range_add,List.range_succ,List.reverse_append,
        List.reverse_append]
      rfl
    rw [List.range_succ,List.reverse_append]
    exact (mach.frame r _ _ arr (safe n (by omega))).trans (ih (by omega))

theorem afterWait (mach : Machine c g v sg imm arg) (tr : Arrive g b xs)
    (lin : linear g b = true) (test : batch c a b r off = true) : sg (b::xs) r = arg off := by
  have eq := prefixPath lin tr (Nat.le_refl _)
  subst xs
  apply mach.retire _ _ _ _ test tr
  all_goals
    simp only [batch,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at test
    apply initial mach tr test.1.1.1.1.2
    intro i hi
    first | exact (test.1.2 i hi).1.1 | exact (test.1.2 i hi).1.2

theorem delivered {u : Route} {f : Flow}
    (cover : Covers p g) (ex : ∀ i, Reconverge.label l i = .full → Needs g i c)
    (ok : group c g p l off u = true) (use : feeds c p l u f = true)
    (mach : Machine c g v sg imm arg) (sem : Sem c g o v) (tr : Arrive g f.affine xs) :
    v xs f.gain 2 = imm (arg off) ∧
      v (f.affine::xs) f.z 2 = o.fma (v xs f.score 2) (imm (arg off)) (v xs f.bias 2) := by
  simp only [group,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  simp only [feeds,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at use
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨lin,test⟩,small⟩,even⟩,fit⟩,cpy⟩,mov⟩,_⟩,sc⟩,low⟩,high⟩ := ok
  obtain ⟨⟨⟨half,path⟩,fm⟩,active⟩ := use
  obtain ⟨y,⟨arr,_⟩,live,eq⟩ := carry sem tr (reaching ex cover path) 2
  have fetch : ∀ j z, link c p u.drain j u.reg = true → Arrive g j z → sg z u.reg = arg off := by
    intro j z edge atJ
    obtain ⟨t,w,h⟩ := transport cover edge atJ sg (mach.frame _)
    exact h.trans (afterWait mach w lin test)
  have gain : v xs f.gain 2 = imm (arg off) := by
    rw [eq]
    rcases half with e|e
    · rw [e]
      exact (mach.move _ _ _ _ 0 fit small even (by decide) arr live mov).trans
        (congrArg imm (fetch _ _ low arr))
    obtain ⟨z,cp,h⟩ := transport cover high arr sg (mach.frame _)
    rw [e,mach.move _ _ _ _ 1 fit small even (by decide) arr live mov,h,
      mach.copy _ _ _ _ small (by omega) cp cpy,fetch _ _ sc cp]
  have write := sem.write _ _ _ _ _ tr (ex _ active) fm
  exact ⟨gain,by simpa only [applyOp,gain] using write⟩

def Bound (c : Code) (fs : List Flow) (off : Nat) :=
  ∀ g, Sync.graph c = some g → ∀ f ∈ fs, ∀ xs, Arrive g f.affine xs →
    ∀ {α : Type} {v : CausalFlow.State α} {sg imm arg} {o : Ops α},
      Machine c g v sg imm arg → Sem c g o v →
      v xs f.gain 2 = imm (arg off) ∧
      v (f.affine::xs) f.z 2 = o.fma (v xs f.score 2) (imm (arg off)) (v xs f.bias 2)

theorem certify {fs q} (ok : accepts c l fs q off = true) (exec : Reconverge.accepts c l = true) :
    Bound c fs off := by
  intro g graph f hf xs tr α v sg imm arg o mach sem
  simp only [Reconverge.accepts,graph] at exec
  have live : ∀ i, Reconverge.label l i = .full → Needs g i c := by
    intro i lab s reach
    have inv := Reconverge.invariant exec reach
    rw [lab] at inv
    exact inv
  simp only [accepts,graph,Option.any_some,Bool.and_eq_true,List.all_eq_true,List.any_eq_true] at ok
  obtain ⟨alt,mem,test⟩ := ok.2 f hf
  exact delivered (covered ok.1.1) live (ok.1.2 alt mem) test mach sem tr

#print axioms certify

-- Offsets 0xd8 and 0xdc are adjacent FP32 fields. Preserve the
-- destination and all consumers, then verify the altered program too.
def redirect (c : Code) (q : Bool) :=
  let u := route q false
  c.setIfInBounds u.issue (two (0xc0020002+64*u.reg) 0xd8)

def mutation (c : Code) (l : Reconverge.Labels) (fs : List Flow) (q : Bool) :=
  let m := redirect c q
  Sync.graph m == Sync.graph c && Reconverge.accepts m l &&
    !accepts m l fs q && accepts m l fs q 0xd8

def Fault (c : Code) (fs : List Flow) (q : Bool) :=
  Sync.graph (redirect c q) = Sync.graph c ∧ Bound c fs 0xdc ∧ Bound (redirect c q) fs 0xd8

theorem fault {fs q} (ok : accepts c l fs q = true) (exec : Reconverge.accepts c l = true)
    (test : mutation c l fs q = true) : Fault c fs q := by
  simp only [mutation,Bool.and_eq_true,beq_iff_eq] at test
  exact ⟨test.1.1.1,certify ok exec,certify test.2 test.1.1.2⟩

#print axioms fault

end Hcu.Attention.Gain
