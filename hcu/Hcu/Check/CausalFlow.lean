import Hcu.Check.CausalSource

namespace Hcu.Attention.CausalFlow
open Raw CausalSource WidePack

-- One lane. Histories are reverse lists of actual PCs, not static
-- instruction numbers. Ports 0/1 are BF16 halves, port 2 reads FP32.
abbrev Hist := List Nat
abbrev State (α : Type) := Hist → Nat → Nat → α
inductive Op where
  | fma (s k b : Nat)
  | exp (v : Nat)
  | sub (d t : Nat)
  | mul (x y : Nat)
  | pack (v : Nat)

def decodes (c : Code) (pc r h : Nat) (op : Op) : Bool :=
  r < 256 &&
  match op with
  | .fma s k b => h == 2 && [0,1].any fun i =>
      i ≤ r && i ≤ s && i ≤ k && i ≤ b &&
      [r,s,k,b].all (fun a => a-i < 255) &&
      c[pc]? == some (two (0xd3934000+(r-i))
        (0x18000000 + triplet (s-i) (k-i) (b-i)))
  | .exp v => h == 2 && v < 256 && c[pc]? == some (0x7e004100+r*131072+v)
  | .sub d t => h == 2 && d < 256 && t < 256 && c[pc]? == some (binary 0x04000000 r d t)
  | .mul x y => h == 2 && x < 256 && y < 256 && c[pc]? == some (binary 0x0a000000 r x y)
  | .pack v =>
      let w := snd c pc
      let lo := w%512-256
      let hi := w/512-256
      h < 2 && lo < 256 && hi < 256 &&
      (c[pc]? == some (packWord true r lo hi) || c[pc]? == some (packWord false r lo hi)) &&
        v == (if h == 0 then lo else hi)

variable {α : Type} {g : Sync.Graph} {c : Code}
def applyOp (o : Ops α) (v : Nat → Nat → α) : Op → α
  | .fma s k b => o.fma (v s 2) (v k 2) (v b 2)
  | .exp x => o.exp2 (v x 2)
  | .sub d t => o.sub (v d 2) (v t 2)
  | .mul x y => o.mul (v x 2) (v y 2)
  | .pack x => o.convert (v x 2)

-- Local ISA obligations only. Neither clause names the kernel, P, dS,
-- a source path, or the final value. Loads are viewed at retirement.
structure Sem (c : Code) (g : Sync.Graph) (o : Ops α) (v : State α) : Prop where
  frame : ∀ pc x r h, Arrive g pc x → preserved c pc (256+r) = true →
    v (pc::x) r h = v x r h
  write : ∀ pc x r h op, Arrive g pc x → Needs g pc c → decodes c pc r h op = true →
    v (pc::x) r h = applyOp o (v x) op

def Prior (g : Sync.Graph) (x : Hist) (pc : Nat) (y : Hist) :=
  Arrive g pc y ∧ ∃ gap, x = gap ++ pc::y

variable {o : Ops α} {v : State α} {i j r : Nat} {x : Hist}

theorem carry (sem : Sem c g o v) (path : Arrive g j x)
    (edge : Reaches g c (fixed j r 1 i)) (port : Nat) :
    ∃ y, Prior g x i y ∧ Needs g i c ∧ v x r port = v (i::y) r port := by
  obtain ⟨p,a,y,src,full,eq,safe⟩ := edge x path
  change (p == i) = true at src
  obtain rfl := beq_iff_eq.mp src
  refine ⟨y,⟨earlier path eq,a,eq⟩,full rfl,?_⟩
  clear edge full
  change ∀ k ∈ a, ∀ b, b < 1 → preserved c k (256+r+b) = true at safe
  subst x
  induction a generalizing j with
  | nil => rfl
  | cons u a ih =>
    have prev : Arrive g u (a ++ p::y) := earlier path (a:=[]) rfl
    rw [List.cons_append,sem.frame u _ r port prev (by simpa using safe u (by simp) 0 (by decide))]
    exact ih (fun k h => safe k (List.mem_cons_of_mem _ h)) prev

theorem compute (sem : Sem c g o v) (path : Arrive g j x)
    (edge : Reaches g c (fixed j r 1 i)) {port op}
    (ins : decodes c i r port op = true) :
    ∃ y, Prior g x i y ∧ v x r port = applyOp o (v y) op := by
  obtain ⟨y,p,full,eq⟩ := carry sem path edge port
  exact ⟨y,p,eq.trans (sem.write i y r port op p.1 full ins)⟩

def ends (qs : List Chain) (s : Flow) :=
  qs.any fun q => !q.transposed && q.steps.getLast?.any fun t =>
    t.pc == s.dpPC && t.dst ≤ s.dp && s.dp < t.dst+4

def correction (c : Code) (s : Flow) :=
  let tag := fst c s.deltaPC / 65536
  let dst := snd c s.deltaPC / 2^24
  let size := if tag == 0xdc50 then 1 else if tag == 0xdc5c then 4 else 0
  c[s.deltaPC]?.any (fun w => radix ≤ w) &&
    dst+size ≤ 256 && dst ≤ s.delta && s.delta < dst+size

def encoded (c : Code) (qs : List Chain) (s : Flow) :=
  decodes c s.pack s.dst s.half (.pack s.src) &&
  decodes c s.affine s.z 2 (.fma s.score s.gain s.bias) &&
  decodes c s.exponential s.p 2 (.exp s.z) &&
  if s.mul == 0 then s.src == s.p else
    decodes c s.sub s.diff 2 (.sub s.dp s.delta) &&
    decodes c s.mul s.src 2 (.mul s.diff s.p) &&
    ends qs s && correction c s

def deps (s : Flow) : List Demand :=
  [fixed s.exponential s.z 1 s.affine] ++
  if s.mul == 0 then [fixed s.pack s.p 1 s.exponential]
  else [fixed s.pack s.src 1 s.mul,fixed s.mul s.p 1 s.exponential,
        fixed s.mul s.diff 1 s.sub,fixed s.sub s.dp 1 s.dpPC,fixed s.sub s.delta 1 s.deltaPC]

def probability (o : Ops α) (v : State α) (s : Flow) (a : Hist) :=
  o.exp2 (o.fma (v a s.score 2) (v a s.gain 2) (v a s.bias 2))

def Origin (g : Sync.Graph) (s : Flow) (x a : Hist) :=
  ∃ e, Prior g x s.exponential e ∧ Prior g e s.affine a

theorem prob (sem : Sem c g o v) (path : Arrive g j x) {s : Flow}
    (p : Reaches g c (fixed j s.p 1 s.exponential))
    (f : Reaches g c (fixed s.exponential s.z 1 s.affine))
    (fm : decodes c s.affine s.z 2 (.fma s.score s.gain s.bias) = true)
    (ex : decodes c s.exponential s.p 2 (.exp s.z) = true) :
    ∃ a, Origin g s x a ∧ v x s.p 2 = probability o v s a := by
  obtain ⟨e,pe,xe⟩ := compute sem path p ex
  obtain ⟨a,pa,ea⟩ := compute sem pe.1 f fm
  exact ⟨a,⟨e,pe,pa⟩,xe.trans (congrArg o.exp2 ea)⟩

-- Algebraic result at the point consuming a packed half. Keep each
-- operand indexed by its own occurrence of the actual producer.
def Result (o : Ops α) (v : State α) (g : Sync.Graph) (s : Flow) (x : Hist) :=
  ∃ p, Prior g x s.pack p ∧
  if s.mul = 0 then
    ∃ a, Origin g s p a ∧ v x s.dst s.half = o.convert (probability o v s a)
  else
    ∃ m a u d t, Prior g p s.mul m ∧ Origin g s m a ∧ Prior g m s.sub u ∧
      Prior g u s.dpPC d ∧ Prior g u s.deltaPC t ∧
      v x s.dst s.half = o.convert (o.mul
        (o.sub (v (s.dpPC::d) s.dp 2) (v (s.deltaPC::t) s.delta 2)) (probability o v s a))

theorem actual (sem : Sem c g o v) (path : Arrive g j x)
    {s : Flow} {qs} (ins : encoded c qs s = true)
    (link : Reaches g c (fixed j s.dst 1 s.pack))
    (edges : ∀ d ∈ deps s, Reaches g c d) : Result o v g s x := by
  simp only [encoded,Bool.and_eq_true] at ins
  obtain ⟨⟨⟨pack,fm⟩,ex⟩,rest⟩ := ins
  obtain ⟨p,hp,out⟩ := compute sem path link pack
  change v x s.dst s.half = o.convert (v p s.src 2) at out
  refine ⟨p,hp,?_⟩
  have f := edges (fixed s.exponential s.z 1 s.affine) (by simp [deps])
  split
  next h =>
    simp only [h,beq_self_eq_true,ite_true,beq_iff_eq] at rest
    have b := edges (fixed s.pack s.p 1 s.exponential) (by simp [deps,h])
    obtain ⟨a,pa,ha⟩ := prob sem hp.1 b f fm ex
    exact ⟨a,pa,by rw [out,rest,ha]⟩
  next h =>
    simp only [show (s.mul == 0) = false from by simp [h], Bool.false_eq_true,
      ite_false,Bool.and_eq_true] at rest
    obtain ⟨⟨⟨sub,mul⟩,_⟩,_⟩ := rest
    obtain ⟨m,pm,hm⟩ := compute sem hp.1 (edges _ (by simp [deps,h])) mul
    obtain ⟨a,pa,ha⟩ := prob sem pm.1 (edges _ (by simp [deps,h])) f fm ex
    obtain ⟨u,pu,hu⟩ := compute sem pm.1 (edges _ (by simp [deps,h])) sub
    obtain ⟨d,pd,_,hd⟩ := carry sem pu.1
      (edges (fixed s.sub s.dp 1 s.dpPC) (by simp [deps,h])) 2
    obtain ⟨t,pt,_,ht⟩ := carry sem pu.1
      (edges (fixed s.sub s.delta 1 s.deltaPC) (by simp [deps,h])) 2
    simp only [applyOp] at hm hu
    exact ⟨m,a,u,d,t,pm,pa,pu,pd,pt,by rw [out,hm,ha,hu,hd,ht]⟩

def uses (s : Step) := [(s.lo,s.a),(s.hi,s.a+1)]

def wired (l : Reconverge.Labels) (p : Pred) (c : Code) (fs : List Flow) (t : Step) :=
  (uses t).all fun (pc,reg) =>
    check l p c (fixed t.pc reg 1 pc) &&
    [0,1].all fun h => fs.any fun f => f.pack == pc && f.dst == reg && f.half == h

def accepts (c : Code) (qs : List Chain) (fs : List Flow) (l : Reconverge.Labels) :=
  (Sync.graph c).any fun g =>
    let p := parents g
    CausalSource.covers p g &&
    (fs.all fun s => encoded c qs s && (deps s).all (check l p c)) &&
    qs.all fun q => !q.transposed || q.steps.all (wired l p c fs)

def Delivered (c : Code) (g : Sync.Graph) (qs : List Chain) (fs : List Flow) :=
  ∀ q ∈ qs, q.transposed = true → ∀ t ∈ q.steps, ∀ pair ∈ uses t, ∀ h ∈ [0,1],
    ∃ f ∈ fs, f.pack = pair.1 ∧ f.dst = pair.2 ∧ f.half = h ∧ encoded c qs f = true ∧
      ∀ (α : Type) (o : Ops α) (v : State α), Sem c g o v →
        ∀ x, Arrive g t.pc x → Result o v g f x

def Certified (c : Code) (qs : List Chain) (fs : List Flow) :=
  ∃ g, Sync.graph c = some g ∧ Delivered c g qs fs

theorem certify {qs fs l} (ok : accepts c qs fs l = true)
    (m : Reconverge.accepts c l = true) : Certified c qs fs := by
  cases graph : Sync.graph c with
  | none => simp [accepts,graph] at ok
  | some g =>
    simp only [Reconverge.accepts,graph] at m
    have ex : ∀ i, Reconverge.label l i = .full → Needs g i c := by
      intro i hi s reach
      have inv := Reconverge.invariant m reach
      rw [hi] at inv
      exact inv
    simp only [accepts,graph,Option.any_some,Bool.and_eq_true,List.all_eq_true,
      Bool.or_eq_true,Bool.not_eq_true'] at ok
    have edges := covered ok.1.1
    refine ⟨g,graph,?_⟩
    intro q hq mode t ht pair hp h hh
    have s := (ok.2 q hq).resolve_left (by simp [mode]) t ht
    simp only [wired,List.all_eq_true] at s
    have u := s pair hp
    simp only [Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq] at u
    obtain ⟨f,hf,⟨pc,r⟩,half⟩ := u.2 h hh
    obtain ⟨enc,ds⟩ := ok.1.2 f hf
    refine ⟨f,hf,pc,r,half,enc,?_⟩
    intro β o v sem x path
    exact actual sem path enc (reaching ex edges (by rw [pc,r]; exact u.1))
      (fun d hd => reaching ex edges (ds d hd))


-- The second swap retags both operand registers AND source PCs.
-- A regenerated producer certificate must still distinguish a dot
-- accumulator from a global correction load.
def reverseSub (c : Code) (s : Flow) :=
  c.set! s.sub (binary 0x04000000 s.diff s.delta s.dp)

def swapped (s : Flow) :=
  {s with dp := s.delta, delta := s.dp, dpPC := s.deltaPC, deltaPC := s.dpPC}

def rejects (c : Code) (qs : List Chain) (fs : List Flow) :=
  fs.all fun s =>
    !encoded (c.set! s.exponential 0xbf800000) qs s &&
    !encoded (c.set! s.pack 0xbf800000) qs s &&
    (s.mul == 0 ||
      (decodes (reverseSub c s) s.sub s.diff 2 (.sub s.delta s.dp) &&
       !encoded (reverseSub c s) qs s &&
       !encoded (reverseSub c s) qs (swapped s) &&
       !encoded (c.set! s.deltaPC 0xbf800000) qs s &&
       !encoded (c.set! s.mul (binary 0x0a000000 s.src s.diff s.diff)) qs s))

-- An injected swap changes the independent gradient rule for any
-- unequal inputs at probability one, in exact integer arithmetic.
theorem sign {d t : Int} (ne : d ≠ t) : (d-t)*1 ≠ (t-d)*1 := by omega

end Hcu.Attention.CausalFlow
