noncomputable section
namespace Hcu.Contiguous.Scaled
open Hcu.Accumulation Hcu.Masked.Packet Spec Spec.Numerics Budget WriteQueue
open GridBytes (Byte Sent encode read)
open Finset

abbrev Weights := ℕ → ℕ → ℝ
abbrev Tokens := ℕ → ℝ
def rn (v : ℝ) := FloatFormat.fp32.round v
def cost32 (v : ℝ) := rel32 * |v| + floor32
def cost16 (v : ℝ) := rel16 * |v| + floor16

-- The first v_pk_mul_f32 forms a product of two scales. The next
-- multiplies that rounded product by the accumulator, with a second
-- rounding. Keep both signed factors and allow cancellation in the dot.
def result (p last : ℝ) := rn (rn p * last)
def dotBound (mass : ℝ) := 88/1000 * mass + 1/2^126
def radius (p last mass : ℝ) :=
  cost16 (result p last) + (cost32 (rn p * last) +
    (cost32 p * |last| + |p| * dotBound mass))

theorem round32 (x : ℝ) : |rn x - x| ≤ cost32 x :=
  ErrorBound.abs_roundTo_sub_le FloatFormat.fp32.p FloatFormat.fp32.emin x

theorem combined {last y s p mass : ℝ} (near : |last - s| ≤ dotBound mass)
    (cast : |y - result p last| ≤ cost16 (result p last)) :
    |y-p*s| ≤ radius p last mass := by
  have final := round32 (rn p * last)
  have first : |rn p * last - p * last| ≤ cost32 p * |last| := by
    rw [← sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (round32 p) (abs_nonneg _)
  have dot : |p*last-p*s| ≤ |p| * dotBound mass := by
    rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left near (abs_nonneg _)
  exact (abs_sub_le _ (result p last) _).trans (add_le_add cast
    ((abs_sub_le _ (rn p * last) _).trans (add_le_add final
      ((abs_sub_le _ (p*last) _).trans (add_le_add first dot)))))

-- If two experts differ by less than the budget this theorem makes
-- no assertion that they can be distinguished by a numerical test.
def Against (y center reference bound : ℝ) :=
  |y-center| ≤ bound ∧
  |y-reference| ≤ |center-reference|+bound ∧
  ∀ tol, tol+bound < |center-reference| → ¬ |y-reference| ≤ tol

theorem against {y center reference b : ℝ} (near : |y-center| ≤ b) :
    Against y center reference b := by
  have hi := abs_sub_le y center reference
  have lo := abs_sub_le center y reference
  rw [abs_sub_comm center y] at lo
  exact ⟨near,by linarith,fun _ h hy => by linarith⟩

variable {m : ℕ} {l : Launch m} {a : TensorIn m} {pre : Mem Byte} {n : ℕ} {s : State m Byte}
  {sa : Weights} {sb : Tokens}

def Produces (l : Launch m) (a : TensorIn m) (sa : Weights) (sb : Tokens)
    (job : Job m) (v : Pair Byte) :=
  ∃ (i : Fin (256*m)) (j : Fin 4096), ∃ f p last u w,
    slot i j = job ∧ Reads l.code l.graph l.ext a l.rows i j f ∧
    GridScale.factors l.code l.graph l.ext m i j l.rows sa sb 0 = some p ∧
    0 ≤ u ∧ u ≤ 1/2^18 ∧
    GridFold.Run job.2.2.val 64
      (fun k x y => ∃ z, Alignment.Half f (2*k) u x z ∧ Alignment.Half f (2*k+1) u z y) 0 last ∧
    SafeCast w ∧ word32 w = result (p.1*p.2) last ∧ Sent l.code job.2.2 w v

def total (a : TensorIn m) (i : Fin (256*m)) (j : Fin 4096) (e : Fin 4) :=
  ∑ k, terms a i j e k
def mass (a : TensorIn m) (i : Fin (256*m)) (j : Fin 4096) (e : Fin 4) :=
  ∑ k, |terms a i j e k|

def ideal (a : TensorIn m) (sa : Weights) (sb : Tokens)
    (i : Fin (256*m)) (j : Fin 4096) (e : Fin 4) :=
  (sa e j * sb i) * total a i j e

theorem lastBound {i : Fin (256*m)} {j : Fin 4096} {e : Fin 4} {u last : ℝ} {r : ℕ}
    (hr : r < 128) (pos : 0 ≤ u) (lim : u ≤ 1/2^18)
    (fold : GridFold.Run r 64 (fun k x y =>
      let f := physical (terms a i j e)
      ∃ z, Alignment.Half f (2*k) u x z ∧ Alignment.Half f (2*k+1) u z y) 0 last) :
    |last - total a i j e| ≤ dotBound (mass a i j e) := by
  obtain ⟨c,init,stop,steps⟩ := GridFold.chain hr fold
  change c 256 = last at stop
  have close := Budget.scaled (physical (terms a i j e)) c u last pos lim ⟨init,steps⟩ (by
    rw [stop,sub_self,abs_zero]
    unfold rel16 floor16
    positivity)
  have eq : (fun k => |physical (terms a i j e) k|) = physical (fun k => |terms a i j e k|) := by
    funext k
    unfold physical Budget.extend
    split <;> simp
  rw [eq,reorder,reorder] at close
  exact close

def Measured (l : Launch m) (a : TensorIn m) (sa : Weights) (sb : Tokens)
    (mem : Mem Byte) :=
  ∀ (i : Fin (256*m)) (j : Fin 4096),
    let y := read mem (Dispatch.atCell Entry.output 4096 i j)
    (l.rows i = 0xffffffff → y = 0) ∧
    ∀ e : Fin 4, l.rows (i.val/256*256) = e.val → l.rows i ≠ 0xffffffff →
      ∃ last w, let p := sa e j * sb i
        SafeCast w ∧ word32 w = result p last ∧
        |last - total a i j e| ≤ dotBound (mass a i j e) ∧
        |y - result p last| ≤ cost16 (result p last) ∧
        ∀ ref, Against y (ideal a sa sb i j e) ref (radius p last (mass a i j e))

theorem completed (inst : CastReplay.Trace l.code) (ok : l.checked)
    (hm : m ∈ Entry.heights) (heads : Headed m l.rows)
    (hg : Entry.graph l.code = some l.graph)
    (src : Source l.code l.graph) (scale : GridScale.Certified l.code)
    (run : Run l (Produces l a sa sb) pre n s) (done : Finished s) :
    Measured l a sa sb s.mem ∧ ∀ p, Outside m p → s.mem p = pre p := by
  obtain ⟨_,_,g,hg',all⟩ := scale
  have eq : g = l.graph := Option.some.inj (hg'.symm.trans hg)
  subst g
  have inv := frame ok Byte _ _ _ _ run
  refine ⟨?_,inv.2.1⟩
  intro i j
  obtain ⟨i',j',f,p,last,u,w,same,readOK,sc,pos,lim,fold,safe,val,packet⟩ :=
    inv.2.2.2.2.1 i j (done _)
  obtain ⟨rfl,rfl⟩ := oneCell ok same
  have head := heads (i'.val/256) (by omega)
  obtain ⟨_,_,loaded⟩ := all m hm l.ext i' j' l.rows i'.isLt j'.isLt head
  simp only [GridScale.Cell,Dispatch.writer] at loaded
  obtain ⟨_,_,_,_,_,_,_,_,values⟩ := loaded
  rw [values] at sc
  cases sc
  have lane := (slot (m:=m) i' j').2.2.isLt
  have bytes := (GridBytes.sent inst lane safe).mp packet
  dsimp only [GridBytes.read]
  rw [bytes]
  constructor
  · intro pad
    apply GridBytes.exactZero safe
    simpa [pad,result,rn,FloatFormat.round,ErrorBound.roundTo_zero] using val
  intro e he live
  rw [he,ite_eq_right live] at val
  have stream := (src m hm l.ext _ _ i' j' e he _).mp readOK
  subst f
  have delta := lastBound (a:=a) (i:=i') (j:=j') (e:=e) lane pos lim fold
  have endRound := storedBound safe
  rw [GridBytes.unpack safe]
  rw [val] at endRound
  exact ⟨last,w,safe,val,delta,endRound,fun _ => against (combined delta endRound)⟩

#print axioms completed

-- Equal data in all experts isolates only the two scale buffers.
def uniform (m : ℕ) (rows : ℕ → ℕ) : TensorIn m :=
  {diagnostic m rows with b := fun _ _ _ => 1}

def tagA : Weights := fun e j => (GridScale.ws e j : ℝ)
def tagB : Tokens := fun i => (GridScale.xs i : ℝ)

theorem ones (rows : ℕ → ℕ) (i : Fin (256*m)) (j : Fin 4096) (e : Fin 4) :
    terms (uniform m rows) i j e = terms (diagnostic m rows) i j 0 ∧
    total (uniform m rows) i j e = 4096 ∧ mass (uniform m rows) i j e = 4096 := by
  have one (k) : terms (uniform m rows) i j e k = 1 := by
    change ((1:ℤ):ℝ)*1 = 1
    norm_num
  refine ⟨?_,?_,?_⟩
  · funext k
    rw [one]
    change 1 = ((1:ℤ):ℝ)*(((0:ℤ)+1:ℤ):ℝ)
    norm_num
  · simp [total,one]
  · simp [mass,one]

def tagProduct (e i j : ℕ) := GridScale.ws e j * GridScale.xs i
theorem tagSize {e i j : ℕ} (he : e < 4) :
    0 < tagProduct e i j ∧ tagProduct e i j ≤ 2159 := by
  have a : GridScale.ws e j ≤ 127 := by unfold GridScale.ws; omega
  have b : GridScale.xs i ≤ 17 := by unfold GridScale.xs; omega
  exact ⟨Nat.mul_pos (by unfold GridScale.ws; omega) (by unfold GridScale.xs; omega),
    Nat.mul_le_mul a b⟩

-- Construct an actual finite FP32 word for every exact tag product,
-- so that a proof about completed writes has a concrete execution.
theorem natWord {d : ℕ} (bound : d < 2^24) :
    ∃ w, SafeCast w ∧ word32 w = (d : ℝ) := by
  by_cases zero : d = 0
  · subst d
    simpa using (show ∃ w, SafeCast w ∧ word32 w = 0 from ⟨_,GridBytes.zeroWord⟩)
  let n := d.log2
  have lo : 2^n ≤ d := Nat.log2_self_le zero
  have hi : d < 2^n*2 := by rw [← pow_succ]; exact Nat.lt_log2_self
  have le : n ≤ 23 := by
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 24 ≤ n by omega)
    omega
  let q := 2^(23-n)
  let k := d*q
  have prod : 2^n*q = 8388608 := by
    unfold q
    rw [← pow_add,Nat.add_sub_of_le le]; rfl
  have a : 8388608 ≤ k := prod ▸ Nat.mul_le_mul_right q lo
  have b : k < 16777216 := by
    have lt := Nat.mul_lt_mul_of_pos_right hi (show 0 < q by unfold q; positivity)
    rw [Nat.mul_right_comm,prod] at lt
    exact lt
  let w := (126+n)*8388608+k
  have exp : exp32 w = 127+n := by unfold exp32 w; omega
  have mant : mant32 w = k := by unfold mant32; rw [exp,ite_eq_right (by omega)]; unfold w; omega
  have safe : SafeCast w := by unfold SafeCast w; omega
  refine ⟨w,safe,?_⟩
  have sign : w < 2147483648 := by unfold w; omega
  rw [word32,ite_eq_left sign,one_mul,mant,unit32,exp]
  have ex : ((max 1 (127+n) : ℕ) : ℤ)-150 = -((23-n:ℕ):ℤ) := by omega
  rw [ex,zpow_neg,zpow_natCast]
  unfold k q
  push_cast
  rw [mul_inv_cancel_right₀ (by positivity)]

theorem exactProduct {d : ℕ} (sz : d ≤ 2159) :
    rn (d:ℝ) = d ∧ result d 4096 = (↑(d*4096:ℕ) : ℝ) := by
  have a : rn (d:ℝ) = d := GridBytes.roundNat (by omega)
  refine ⟨a,?_⟩
  rw [result,a,← show ((d*4096:ℕ):ℝ) = d * (4096:ℝ) by push_cast; rfl]
  exact GridBytes.roundNat (by omega)

theorem supplied (hm : m ∈ Entry.heights) (ok : l.checked) (heads : Headed m l.rows)
    (hg : Entry.graph l.code = some l.graph) (src : Source l.code l.graph)
    (scale : GridScale.Certified l.code) (inst : CastReplay.Trace l.code) :
    Supplied (Produces l (uniform m l.rows) tagA tagB) := by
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
  have repr : ∃ w, SafeCast w ∧ word32 w =
      result (tagA e j * (if l.rows i = 0xffffffff then 0 else tagB i)) 4096 := by
    split
    · simpa [result,rn,FloatFormat.round,ErrorBound.roundTo_zero] using
        (show ∃ w, SafeCast w ∧ word32 w = 0 from ⟨_,GridBytes.zeroWord⟩)
    · have sz := (tagSize (i:=i) (j:=j) e.isLt).2
      have eq : tagA e j * tagB i = (tagProduct e i j : ℝ) := by
        simp only [tagA,tagB,tagProduct,Nat.cast_mul]
      rw [eq,(exactProduct sz).2]
      exact natWord (by omega)
  obtain ⟨w,safe,val⟩ := repr
  have lane := (slot (m:=m) i j).2.2.isLt
  have folded := GridBytes.tagRun l.rows i j 0 lane
  rw [show tag (0 : Fin 4).val = 4096 by norm_num [tag]] at folded
  refine ⟨encode w,i,j,physical (terms (diagnostic m l.rows) i j 0),_,4096,0,w,rfl,?_,values ℝ tagA tagB 0,
    le_rfl,by norm_num,folded,safe,val,
    (GridBytes.sent inst lane safe).mpr rfl⟩
  apply (src m hm _ _ _ i j e rfl _).mpr
  rw [(ones l.rows i j e).1]

#print axioms supplied

-- Bound for the all-ones witness only. The factor 380 is obtained
-- from the accumulation estimate 361, the FP32 product error ≤1
-- and the BF16 conversion error ≤18, in units of the tag product.
theorem tagError {d : ℕ} {x y : ℝ} (pos : 0 < d) (sz : d ≤ 2159)
    (hx : |x-4096| ≤ dotBound 4096)
    (hy : |y-result d x| ≤ cost16 (result d x)) :
    |y - (d:ℝ)*4096| ≤ 380*d := by
  have hd : (1:ℝ) ≤ d := by exact_mod_cast pos
  have exact := (exactProduct sz).1
  unfold result at hy
  rw [exact] at hy
  have close : |x-4096| ≤ 361 := hx.trans (by norm_num [dotBound])
  have small : |x| ≤ 4457 := by
    have both := abs_le.mp close
    rw [abs_le]
    constructor <;> linarith
  have scaled : |(d:ℝ)*x| ≤ 4457*d := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg d),mul_comm]
    exact mul_le_mul_of_nonneg_right small (Nat.cast_nonneg d)
  have second : |rn (d*x)-d*x| ≤ (d:ℝ) := by
    apply (round32 _).trans
    norm_num [cost32,rel32,floor32,FloatFormat.fp32,FloatFormat.emin,FloatFormat.p]
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg d)] at scaled
    linarith only [hd,scaled]
  have size : |rn (d*x)| ≤ 4458*d := by
    have t := abs_sub_le (rn (d*x)) (d*x) 0
    simp only [sub_zero] at t
    linarith only [scaled,t,second]
  have last : |y-rn (d*x)| ≤ 18*d := by
    apply hy.trans
    norm_num [cost16,rel16,floor16,FloatFormat.bf16,FloatFormat.emin,FloatFormat.p]
    linarith only [hd,size]
  have first : |(d:ℝ)*x-d*4096| ≤ 361*d := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg d),mul_comm]
    exact mul_le_mul_of_nonneg_right close (Nat.cast_nonneg d)
  linarith only [first,second,last,abs_sub_le y (rn (d*x)) (d*4096),abs_sub_le (rn (d*x)) (d*x) (d*4096)]

def fitsTag (y : ℝ) (e i j : ℕ) :=
  |y-(tagProduct e i j:ℝ)*4096| ≤ 380*(tagProduct e i j:ℝ)

theorem disjoint {e r i j : ℕ} {y : ℝ} (lt : e < r) (hr : r < 4)
    (a : fitsTag y e i j) (b : fitsTag y r i j) : False := by
  have first := (abs_le.mp a).2
  have second := (abs_le.mp b).1
  have step : GridScale.ws e j + 32 ≤ GridScale.ws r j := by unfold GridScale.ws; omega
  have gap : tagProduct e i j + 32 * GridScale.xs i ≤ tagProduct r i j := by
    rw [tagProduct,tagProduct,← Nat.add_mul]
    exact Nat.mul_le_mul_right _ step
  have hi : tagProduct r i j ≤ 127 * GridScale.xs i :=
    Nat.mul_le_mul_right _ (show GridScale.ws r j ≤ 127 by unfold GridScale.ws; omega)
  have lo : 0 < GridScale.xs i := by unfold GridScale.xs; omega
  have g : (tagProduct e i j : ℝ) + 32 * GridScale.xs i ≤ tagProduct r i j := by exact_mod_cast gap
  have h : (tagProduct r i j : ℝ) ≤ 127 * GridScale.xs i := by exact_mod_cast hi
  have p : (0:ℝ) < GridScale.xs i := by exact_mod_cast lo
  linarith only [first,second,g,h,p]

#print axioms tagError
#print axioms disjoint

def RunsToEnd (l : Launch m) :=
  ∀ pre : Mem Byte, ∃ n s, Run l (Produces l (uniform m l.rows) tagA tagB) pre n s ∧ Finished s

def Refines (l : Launch m) :=
  RunsToEnd l ∧
  ∀ a sa sb pre n s, Run l (Produces l a sa sb) pre n s → Finished s →
    Measured l a sa sb s.mem ∧ (∀ p, Outside m p → s.mem p = pre p)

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
    obtain ⟨n,s,_,run,done⟩ := ((frame ok Byte (Produces l (uniform m rows) tagA tagB) pre 0 _
      Run.begin).2.2.2.2.2 packets).2
    exact ⟨_,_,run,done⟩
  intro a sa sb pre n s run done
  exact completed inst ok hm heads hg src scale run done

def AtTag (bad : List ℕ) (rows : ℕ → ℕ) (i j : ℕ) (y : ℝ) :=
  if rows i = 0xffffffff then i ∉ bad ∧ y = 0 else
    fitsTag y (rows (NV.base i)) i j ∧ (fitsTag y (rows i) i j ↔ i ∉ bad)

def Audit (code : Attention.Raw.Code) (table : Array Nat) (bad : List Nat) (m : ℕ) :=
  let rows := NV.lookup table
  ∃ g, Entry.graph code = some g ∧
    let l : Launch m := ⟨code,g,true,rows⟩
    RunsToEnd l ∧
    ∀ pre n s, Run l (Produces l (uniform m rows) tagA tagB) pre n s → Finished s →
      (∀ p, Outside m p → s.mem p = pre p) ∧
      ∀ (i : Fin (256*m)) (j : Fin 4096),
        AtTag bad rows i j (read s.mem (Dispatch.atCell Entry.output 4096 i j))

theorem audited {code table bad m} (grid : Certified code)
    (ok : NV.audit table bad m = true) : Audit code table bad m := by
  obtain ⟨g,hg,all⟩ := grid
  simp only [NV.audit,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Bool.or_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨size,hm⟩,valid⟩,report⟩ := ok
  let rows := NV.lookup table
  have good : Headed m rows := by
    intro y hy
    have he := (valid (y*256) (by omega)).2
    simpa [NV.base,rows,Nat.mul_div_cancel _ (by decide : 0 < 256)] using he
  obtain ⟨inhab,done⟩ := all m hm true rows good
  refine ⟨g,hg,inhab,?_⟩
  intro pre n s run stop
  obtain ⟨measure,outside⟩ := done _ _ _ pre n s run stop
  refine ⟨outside,?_⟩
  intro i j
  have lt : i.val < table.size := by rw [size]; exact i.isLt
  obtain ⟨lane,head⟩ := valid _ lt
  have member : i.val ∈ bad ↔ rows i ≠ 0xffffffff ∧ rows i ≠ rows (NV.base i) := by
    rw [← report]
    simp only [List.mem_filter,List.mem_range,lt,Bool.and_eq_true,bne_iff_ne,rows,true_and]
  unfold AtTag
  split
  next invalid =>
    exact ⟨fun h => (member.mp h).1 invalid,(measure i j).1 invalid⟩
  next live =>
    have hr := lane.resolve_left live
    let e : Fin 4 := ⟨_,head⟩
    obtain ⟨last,w,safe,packed,close,cast,_⟩ := (measure i j).2 e rfl live
    have one := ones rows i j e
    rw [one.2.1,one.2.2] at close
    have equal : tagA e j * tagB i = (tagProduct e i j : ℝ) := by
      simp only [tagA,tagB,tagProduct,Nat.cast_mul]
    rw [equal] at cast
    have sz := tagSize (i:=i) (j:=j) head
    have near := tagError sz.1 sz.2 close cast
    refine ⟨near,?_,?_⟩
    · intro hit badRow
      have ne := (member.mp badRow).2
      rcases lt_or_gt_of_ne ne with h | h
      · exact disjoint h head hit near
      · exact disjoint h hr near hit
    · intro accepted
      have eq : rows i = rows (NV.base i) :=
        Classical.byContradiction fun ne => accepted (member.mpr ⟨live,ne⟩)
      change fitsTag _ (rows i) i j
      rw [eq]
      exact near

#print axioms certify
#print axioms audited

end Hcu.Contiguous.Scaled
end
