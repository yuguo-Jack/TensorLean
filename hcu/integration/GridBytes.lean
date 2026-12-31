noncomputable section
namespace Hcu.Contiguous.GridBytes
open Hcu.Accumulation Hcu.Masked.Packet Spec Spec.Numerics Budget WriteQueue

abbrev Byte := Fin 256

-- One little-endian short in byte-addressed memory.
def splitWord (z : ℕ) : Pair Byte :=
  (⟨z%256,by omega⟩,⟨z/256%256,by omega⟩)

def encode (w : ℕ) := splitWord (Interior.pack w false)

def Sent (c : Attention.Raw.Code) (r w : ℕ) (v : Pair Byte) :=
  ∃ z, CastReplay.Emits c r w z ∧ v = splitWord z

theorem sent {c r w v} (all : CastReplay.Trace c) (hr : r < 128) (safe : SafeCast w) :
    Sent c r w v ↔ v = encode w := by
  have fin : w/8388608%256 < 255 := by unfold SafeCast at safe; omega
  have ordered : CastReplay.nan w = false := by
    simp [CastReplay.nan,show w/8388608%256 ≠ 255 by omega]
  simp only [Sent,CastReplay.emits all hr,CastReplay.convert,ordered,exists_eq_left,encode]

def decode (v : Pair Byte) := word32 ((v.1.val + 256*v.2.val)*65536)
def read (mem : Mem Byte) (p : ℕ) := decode (peek mem p)

theorem unpack {w} (h : SafeCast w) : decode (encode w) = word32 (stored w) := by
  have small := (alignedBound h).1
  unfold stored at small
  change word32 ((Masked.Grid.epilogue w % 256 + 256*(Masked.Grid.epilogue w / 256 % 256))*65536) = _
  rw [Nat.mod_eq_of_lt (show Masked.Grid.epilogue w / 256 < 256 by omega),Nat.mod_add_div]
  rfl

variable {m : ℕ} {l : Launch m} {a : TensorIn m} {pre : Mem Byte} {n : ℕ} {s : State m Byte}

-- The model allows all finite FP32 results from the 8+8 arithmetic
-- relation. No expected D address, value, expert or tolerance appears
-- in the send rule. Failed conversion is not a zero or a successful store.
def Produces (l : Launch m) (a : TensorIn m) (job : Job m) (v : Pair Byte) :=
  ∃ (i : Fin (256*m)) (j : Fin 4096), ∃ f p last u w,
    slot i j = job ∧ Reads l.code l.graph l.ext a l.rows i j f ∧
    GridScale.factors l.code l.graph l.ext m i j l.rows (fun _ _ => (1:ℝ)) (fun _ => 1) 0 = some p ∧
    0 ≤ u ∧ u ≤ 1/2^18 ∧
    GridFold.Run job.2.2.val 64
      (fun k x y => ∃ z, Alignment.Half f (2*k) u x z ∧ Alignment.Half f (2*k+1) u z y) 0 last ∧
    SafeCast w ∧ word32 w = (p.1*p.2)*last ∧
    Sent l.code job.2.2 w v

theorem completed (all : CastReplay.Trace l.code) (ok : l.checked) (run : Run l (Produces l a) pre n s) (done : Finished s) :
    Written l.code l.graph l.ext a l.rows (read s.mem) ∧
    ∀ p, Outside m p → s.mem p = pre p := by
  have inv := frame ok Byte _ _ _ _ run
  refine ⟨?_,inv.2.1⟩
  intro i j
  obtain ⟨i',j',f,p,last,u,w,eq,src,sc,pos,small,fold,safe,val,packet⟩ :=
    inv.2.2.2.2.1 i j (done _)
  obtain ⟨rfl,rfl⟩ := oneCell ok eq
  refine ⟨f,_,_,_,src,(mapped ok i' j').2.2.2,p,last,u,sc,pos,small,fold,?_⟩
  have bytes := (sent all (slot i' j').2.2.isLt safe).mp packet
  dsimp only [read]
  rw [bytes,unpack safe,← val]
  exact storedBound safe

#print axioms completed

-- Any natural less than 2^24 has a terminating FP32 representation.
theorem roundNat {d : ℕ} (hd : d < 2^24) : FloatFormat.fp32.round (d : ℝ) = (d : ℝ) := by
  by_cases h : d = 0
  · subst d
    rw [Nat.cast_zero,FloatFormat.round,ErrorBound.roundTo_zero]
  have pos : 0 < |(d:ℝ)| := abs_pos.mpr (by exact_mod_cast h)
  have upper : Int.log 2 |(d:ℝ)| < 24 := by
    by_contra! big
    have hlog := Int.zpow_log_le_self (b:=2) (by norm_num) pos
    have exp := (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ (2:ℕ)) big).trans hlog
    rw [abs_of_nonneg (Nat.cast_nonneg _)] at exp
    norm_num at exp hd
    omega
  let e := max (Int.log 2 |(d:ℝ)|) FloatFormat.fp32.emin
  have le : e ≤ 23 := by
    unfold e
    rw [show FloatFormat.fp32.emin = -126 by decide]
    omega
  let k := (23-e).toNat
  have eq : (k : ℤ) = 23-e := by unfold k; omega
  have mul : ((↑((d:ℤ)*2^k)):ℝ) * 2^(e-23) = (d:ℝ) := by
    push_cast
    rw [mul_assoc,← zpow_natCast (2:ℝ) k,← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),eq]
    simp
  have div : (d:ℝ) / 2^(e-23) = (↑((d:ℤ)*2^k):ℝ) := by
    rw [div_eq_iff (by positivity)]
    exact mul.symm
  have ul : ulp FloatFormat.fp32.p FloatFormat.fp32.emin (d:ℝ) = 2^(e-23) := by
    unfold ulp
    rw [show (FloatFormat.fp32.p : ℤ) - 1 = 23 by decide]
  have even (x : ℤ) : roundEven (x:ℝ) = x := by unfold roundEven; simp [Int.floor_intCast]
  rw [FloatFormat.round,roundTo,ul,div,even,mul_comm,mul]

-- Give a concrete finite trajectory, including the intermediate half
-- steps. It witnesses existence only. Other permitted trajectories
-- remain universally quantified in the comparison below.
def partialTag (e : Fin 4) (k : ℕ) := ((8*k*(e.val+1) : ℕ) : ℝ)

theorem tagRun (rows : ℕ → ℕ) (i : Fin (256*m)) (j : Fin 4096) (e : Fin 4)
    {r} (hr : r < 128) :
    GridFold.Run r 64
      (fun k x y =>
        let f := physical (terms (diagnostic m rows) i j e)
        ∃ z, Alignment.Half f (2*k) 0 x z ∧ Alignment.Half f (2*k+1) 0 z y)
      0 (tag e) := by
  let f := physical (terms (diagnostic m rows) i j e)
  have half (k : ℕ) (hk : k < 512) :
      Alignment.Half f k 0 (partialTag e k) (partialTag e (k+1)) := by
    apply Alignment.witness f (e:=0)
    · simp
    have groupEq : group f 8 k = (8:ℝ)*(e.val+1) := by
      have eq : group f 8 k = ∑ _ ∈ Finset.range 8, ((e.val:ℝ)+1) := by
        apply Finset.sum_congr rfl
        intro t ht
        have ht' := Finset.mem_range.mp ht
        have small : Feed.logical (8*k+t) < 4096 := by
          unfold Feed.logical Masked.logicalK
          omega
        unfold f physical Budget.extend
        rw [dite_eq_left small]
        change ((1:ℤ):ℝ)*(((e.val:ℤ)+1:ℤ):ℝ) = _
        push_cast
        rw [one_mul]
      rw [eq,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      norm_num
    have exactAdd : partialTag e k + group f 8 k + 0 = partialTag e (k+1) := by
      rw [groupEq]
      unfold partialTag
      push_cast
      ring
    have sz : 8*(k+1)*(e.val+1) < 2^24 := by
      have := Nat.mul_le_mul_left (8*(k+1)) (show e.val+1 ≤ 4 by omega)
      omega
    rw [exactAdd,partialTag,roundNat sz]
  apply GridFold.run hr
  refine ⟨fun k => partialTag e (2*k),?_,?_,?_⟩
  · simp [partialTag]
  · norm_num [partialTag,tag]
  intro k hk
  exact ⟨_,half (2*k) (by omega),by simpa only [mul_add,mul_one,add_assoc] using half (2*k+1) (by omega)⟩

def tagWord (e : Fin 4) := #[0x45800000,0x46000000,0x46400000,0x46800000][e.val]'e.isLt

theorem represented (e : Fin 4) : SafeCast (tagWord e) ∧ word32 (tagWord e) = tag e := by
  fin_cases e <;> norm_num [SafeCast,tagWord,tag,word32,mant32,exp32,unit32]

theorem zeroWord : SafeCast 0 ∧ word32 0 = 0 := by
  norm_num [SafeCast,word32,mant32,exp32]

theorem supplied (hm : m ∈ Entry.heights) (ok : l.checked) (heads : Headed m l.rows)
    (hg : Entry.graph l.code = some l.graph) (src : Budget.Source l.code l.graph)
    (scale : GridScale.Certified l.code) (inst : CastReplay.Trace l.code) :
    Supplied (Produces l (diagnostic m l.rows)) := by
  obtain ⟨_,_,g,hg',all⟩ := scale
  have eq : g = l.graph := Option.some.inj (hg'.symm.trans hg)
  subst g
  intro job
  obtain ⟨i,j,rfl⟩ := covers ok job
  have head := heads (i.val/256) (by omega)
  let e : Fin 4 := ⟨_,head⟩
  obtain ⟨_,_,sc⟩ := all m hm l.ext i j l.rows i.isLt j.isLt head
  simp only [GridScale.Cell,Dispatch.writer] at sc
  obtain ⟨_,_,_,_,_,_,_,_,values⟩ := sc
  have repr : ∃ w, SafeCast w ∧
      word32 w = (1*(if l.rows i = 0xffffffff then 0 else 1))*tag e := by
    split
    · simpa using (show ∃ w, SafeCast w ∧ word32 w = 0 from ⟨_,zeroWord⟩)
    · simpa using (show ∃ w, SafeCast w ∧ word32 w = tag e from ⟨_,represented e⟩)
  obtain ⟨w,safe,val⟩ := repr
  have lane := (slot (m:=m) i j).2.2.isLt
  refine ⟨encode w,i,j,_,_,tag e,0,w,rfl,?_,values ℝ (fun _ _ => 1) (fun _ => 1) 0,
    le_rfl,by norm_num,tagRun l.rows i j e lane,safe,val,(sent inst lane safe).mpr rfl⟩
  exact (src m hm _ _ _ i j e rfl _).mpr rfl

-- For both signs, an FP32 word whose decoded value is zero packs to
-- an exact signed BF16 zero. This does not rely on an error floor.
theorem exactZero {w} (safe : SafeCast w) (zero : word32 w = 0) :
    decode (encode w) = 0 := by
  have mant : mant32 w = 0 := by
    unfold word32 at zero
    have u : unit32 (exp32 w) ≠ 0 := by unfold unit32; positivity
    have sign : (if w < 2147483648 then (1:ℝ) else -1) ≠ 0 := by split <;> norm_num
    exact_mod_cast (mul_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right u)).resolve_left sign
  unfold mant32 exp32 at mant
  have top := safe.1
  have choices : w = 0 ∨ w = 2147483648 := by split at mant <;> omega
  rcases choices with rfl|rfl <;>
    norm_num [unpack safe,stored,Masked.Grid.epilogue,word32,mant32,exp32]

#print axioms supplied
#print axioms exactZero

theorem inactive (trace : CastReplay.Trace l.code) (ok : l.checked) (hm : m ∈ Entry.heights) (heads : Headed m l.rows)
    (hg : Entry.graph l.code = some l.graph) (scale : GridScale.Certified l.code)
    (run : Run l (Produces l a) pre n s) (done : Finished s)
    (i : Fin (256*m)) (j : Fin 4096) (pad : l.rows i = 0xffffffff) :
    read s.mem (Dispatch.atCell Entry.output 4096 i j) = 0 := by
  obtain ⟨_,_,g,hg',all⟩ := scale
  have eq : g = l.graph := Option.some.inj (hg'.symm.trans hg)
  subst g
  obtain ⟨i',j',f,p,last,u,w,same,_,sc,_,_,_,safe,val,packet⟩ :=
    (frame ok Byte _ _ _ _ run).2.2.2.2.1 i j (done _)
  obtain ⟨rfl,rfl⟩ := oneCell ok same
  obtain ⟨_,_,cell⟩ := all m hm l.ext i' j' l.rows i'.isLt j'.isLt (heads _ (by omega))
  simp only [GridScale.Cell,Dispatch.writer] at cell
  obtain ⟨_,_,_,_,_,_,_,_,values⟩ := cell
  rw [values] at sc
  cases sc
  have bytes := (sent trace (slot i' j').2.2.isLt safe).mp packet
  rw [read,bytes]
  exact exactZero safe (by simpa only [ite_eq_left pad,mul_zero,zero_mul] using val)

def RunsToEnd (l : Launch m) (a : TensorIn m) :=
  ∀ pre : Mem Byte, ∃ n s, Run l (Produces l a) pre n s ∧ Finished s

def Refines (l : Launch m) :=
  RunsToEnd l (diagnostic m l.rows) ∧
  ∀ (a : TensorIn m) pre n s, Run l (Produces l a) pre n s → Finished s →
    Written l.code l.graph l.ext a l.rows (read s.mem) ∧
    (∀ p, Outside m p → s.mem p = pre p) ∧
    ∀ (i : Fin (256*m)) (j : Fin 4096), l.rows i = 0xffffffff →
      read s.mem (Dispatch.atCell Entry.output 4096 i j) = 0

def Certified (c : Attention.Raw.Code) :=
  ∃ g, Entry.graph c = some g ∧
    ∀ m, m ∈ Entry.heights → ∀ ext rows, Headed m rows →
      Refines (m:=m) ⟨c,g,ext,rows⟩

theorem certify {c} (reads : ReadResult c) (written : GridResult c)
    (scale : GridScale.Certified c) (inst : CastReplay.Trace c) : Certified c := by
  obtain ⟨g,hg,src,_⟩ := reads
  obtain ⟨g',hg',realized,_⟩ := written
  obtain rfl := Option.some.inj (hg.symm.trans hg')
  refine ⟨g,hg,?_⟩
  intro m hm ext rows heads
  let l : Launch m := ⟨c,g,ext,rows⟩
  have ok : l.checked := (realized m hm ext rows (diagnostic m rows) heads).1
  constructor
  · intro pre
    have packets := supplied hm ok heads hg src scale inst
    obtain ⟨n,s,_,run,done⟩ := ((frame ok Byte (Produces l (diagnostic m rows)) pre 0 _
      Run.begin).2.2.2.2.2 packets).2
    exact ⟨_,_,run,done⟩
  intro a pre n s run done
  obtain ⟨memory,outside⟩ := completed inst ok run done
  exact ⟨memory,outside,inactive inst ok hm heads hg scale run done⟩

def AuditBytes (code : Attention.Raw.Code) (table : Array Nat) (bad : List Nat) (m : ℕ) :=
  let rows := NV.lookup table
  let a := diagnostic m rows
  ∃ g, Entry.graph code = some g ∧
    let l : Launch m := ⟨code,g,true,rows⟩
    RunsToEnd l a ∧
    ∀ pre n s, Run l (Produces l a) pre n s → Finished s →
      (∀ p, Outside m p → s.mem p = pre p) ∧
      ∀ (i : Fin (256*m)) (j : Fin 4096),
        let y := read s.mem (Dispatch.atCell Entry.output 4096 i j)
        AtRow bad rows i y ∧ (rows i = 0xffffffff → y = 0)

theorem audited {code table bad m} (bytes : Certified code)
    (audit : Audit code table bad m) (ok : NV.audit table bad m = true) :
    AuditBytes code table bad m := by
  obtain ⟨g,hg,all⟩ := bytes
  obtain ⟨g',hg',_,_,verdict⟩ := audit
  obtain rfl := Option.some.inj (hg.symm.trans hg')
  simp only [NV.audit,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Bool.or_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨size,hm⟩,valid⟩,_⟩ := ok
  have good : Headed m (NV.lookup table) := by
    intro y hy
    have he := (valid (y*256) (by omega)).2
    simpa [NV.base,Nat.mul_div_cancel _ (by decide : 0 < 256)] using he
  obtain ⟨done,allRuns⟩ := all m hm true _ good
  refine ⟨g,hg,done,?_⟩
  intro pre n s run stop
  obtain ⟨post,out,pad⟩ := allRuns _ pre n s run stop
  exact ⟨out,fun i j => ⟨verdict _ post i j,pad i j⟩⟩

#print axioms certify
#print axioms audited

end Hcu.Contiguous.GridBytes
end
