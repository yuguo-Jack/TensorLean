noncomputable section
namespace Hcu.Attention.LogStatistic
open Finset
open NormalPath (peer gather)
open ScheduledDot (rn ulpBudget one)
open Hcu.Masked.Packet (word32 exp32)

def first (u : Nat → ℝ) (l : Nat) := u l + u (peer l 32)
def plus (x y : ℝ) := rn (x+y)
def stage (u : Nat → ℝ) (l : Nat) := rn (first u l)
def before (u : Nat → ℝ) (l : Nat) := stage u l + stage u (peer l 16)
def reduce (u : Nat → ℝ) (l : Nat) := rn (before u l)
def gatherCost (u : Nat → ℝ) (l : Nat) :=
  ulpBudget (before u l) + (ulpBudget (first u l) + ulpBudget (first u (peer l 16)))

theorem rounded (u : Nat → ℝ) (l : Nat) :
    |reduce u l - gather (· + ·) (32,16) u l| ≤ gatherCost u l := by
  have a := one (first u l)
  have b := one (first u (peer l 16))
  have f := one (before u l)
  change |reduce u l - (first u l + first u (peer l 16))| ≤ _
  have pair : |before u l - (first u l + first u (peer l 16))| ≤
      ulpBudget (first u l) + ulpBudget (first u (peer l 16)) := by
    rw [before,add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add a b)
  exact (abs_sub_le _ (before u l) _).trans (add_le_add f pair)

theorem loggap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |Real.log x - Real.log y| ≤ |x-y| / min x y := by
  have lower := Real.log_le_sub_one_of_pos (div_pos hy hx)
  have upper := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne',div_sub_one hy.ne'] at upper
  rw [Real.log_div hy.ne' hx.ne',div_sub_one hx.ne'] at lower
  have a := (div_le_div_of_nonneg_right (le_abs_self (x-y)) hy.le).trans
    (div_le_div_of_nonneg_left (abs_nonneg _) (lt_min hx hy) (min_le_right x y))
  have b := (div_le_div_of_nonneg_right (le_abs_self (y-x)) hx.le).trans
    (div_le_div_of_nonneg_left (abs_nonneg _) (lt_min hx hy) (min_le_left x y))
  rw [abs_sub_comm y x] at b
  exact abs_le.mpr ⟨by linarith only [lower,b],upper.trans a⟩

def c := word32 NormalPath.ln2
def bump (d : ℝ) : ℕ := if d < word32 0x800000 then 32 else 0
def adjust (d : ℝ) := if d < word32 0x800000 then word32 NormalPath.adjust else 0
def lifted (d : ℝ) := d * 2^(bump d)
def log2 (x : ℝ) := Real.log x / Real.log 2
def raw (d logVal : ℝ) := c * logVal + adjust d
def shifted (d logVal scale mx : ℝ) := scale*mx + rn (raw d logVal)
def result (d logVal scale mx : ℝ) := rn (shifted d logVal scale mx)

theorem correction (d : ℝ) : adjust d = - (bump d : ℝ)*c := by
  unfold adjust bump
  split
  · norm_num [c,NormalPath.adjust,NormalPath.ln2,word32,exp32,
      Hcu.Masked.Packet.mant32,Hcu.Masked.Packet.unit32]
  · simp

theorem log_shift {d : ℝ} (hd : 0 < d) :
    Real.log 2 * (log2 (lifted d) - (bump d : ℝ)) = Real.log d := by
  have nz := (Real.log_pos (show (1:ℝ) < 2 by norm_num)).ne'
  rw [log2,mul_sub,mul_div_cancel₀ _ nz,lifted,Real.log_mul hd.ne' (by positivity),
    Real.log_pow]
  ring

def cost (d logVal scale mx δ : ℝ) :=
  ulpBudget (shifted d logVal scale mx) + (ulpBudget (raw d logVal) +
    (|c| * δ + |c-Real.log 2| * |log2 (lifted d) - (bump d : ℝ)|))

theorem evaluation {d logVal scale mx δ : ℝ} (hd : 0 < d)
    (lg : |logVal-log2 (lifted d)| ≤ δ) :
    |result d logVal scale mx - (scale*mx + Real.log d)| ≤ cost d logVal scale mx δ := by
  have diff : raw d logVal - Real.log d =
      c*(logVal-log2 (lifted d)) + (c-Real.log 2)*(log2 (lifted d) - (bump d : ℝ)) := by
    unfold raw
    rw [correction,← log_shift hd]
    ring
  have e : |raw d logVal - Real.log d| ≤
      |c| * δ + |c-Real.log 2| * |log2 (lifted d) - (bump d : ℝ)| := by
    rw [diff,← abs_mul]
    exact (abs_add_le _ _).trans (add_le_add (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left lg (abs_nonneg _)) le_rfl)
  refine (abs_sub_le _ (shifted d logVal scale mx) _).trans (add_le_add (one _) ?_)
  rw [shifted,add_sub_add_left_eq_sub]
  exact (abs_sub_le _ (raw d logVal) _).trans (add_le_add (one _) e)

#print axioms rounded
#print axioms evaluation

def mass (z : Fin 129 → WithBot ℝ) := ∑ j, weight (z j)
def residual (u : Nat → ℝ) (l : Nat) (z : Fin 129 → WithBot ℝ) (σ : ℝ) :=
  |gather (· + ·) (32,16) u l - mass z * Real.exp (-σ)|

def radius (u : Nat → ℝ) (l : Nat) (z : Fin 129 → WithBot ℝ)
    (σ logVal scale mx δ : ℝ) :=
  cost (reduce u l) logVal scale mx δ +
    (|scale*mx-σ| + (gatherCost u l + residual u l z σ) /
      min (reduce u l) (mass z * Real.exp (-σ)))

-- The reference always uses all live logits. It does not select
-- terms from the verified trace. The residual measures error in the
-- four incoming partial sums before the two wave exchanges.
theorem compare {u : Nat → ℝ} {l : Nat} {z : Fin 129 → WithBot ℝ}
    {logVal scale mx δ : ℝ} (σ : ℝ)
    (positive : 0 < reduce u l) (live : 0 < mass z)
    (lg : |logVal - log2 (lifted (reduce u l))| ≤ δ) :
    |result (reduce u l) logVal scale mx - Real.log (mass z)| ≤
      radius u l z σ logVal scale mx δ := by
  let d := mass z * Real.exp (-σ)
  have pd : 0 < d := mul_pos live (Real.exp_pos _)
  have value : Real.log (mass z) = σ + Real.log d := by
    rw [show d = mass z * Real.exp (-σ) from rfl,
      Real.log_mul live.ne' (Real.exp_pos _).ne',Real.log_exp]
    ring
  have size : |reduce u l - d| ≤ gatherCost u l + residual u l z σ :=
    (abs_sub_le _ (gather (· + ·) (32,16) u l) _).trans (add_le_add (rounded _ _) le_rfl)
  have gap := (loggap positive pd).trans (div_le_div_of_nonneg_right size (lt_min positive pd).le)
  refine (abs_sub_le _ (scale*mx + Real.log (reduce u l)) _).trans
    (add_le_add (evaluation positive lg) ?_)
  rw [value,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add le_rfl gap)

-- A weak absolute bound on the hardware log is all that is
-- needed to separate a 5-versus-4 positive denominator witness.
theorem distinguish {x y e f : ℝ} (h : |x - Real.log 5| ≤ e)
    (q : |y - Real.log 4| ≤ f) (small : e+f < 1/5) : y < x := by
  have diff := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4/5 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at diff
  linarith only [diff,(abs_le.mp h).1,(abs_le.mp q).2,small]

#print axioms compare
#print axioms distinguish

abbrev File := MaskOperands.File
abbrev WaveFile := Nat → File
abbrev Trace := List Nat

def state (y : Trace) (pc : Nat) := StoreValue.history 1536 y pc
def scalar (v : WaveFile) (y : Trace) (l pc r : Nat) := v l (state y pc) r
def bits (v : WaveFile) (y : Trace) (l pc r : Nat) := scalar v y l pc (256+r)
def val (v : WaveFile) (y : Trace) (l pc r : Nat) := word32 (bits v y l pc r)
def finite (w : Nat) := w < 2^32 ∧ exp32 w < 255
def input (v : WaveFile) (y : Trace) (l : Nat) := val v y l 1500 70
def factor (v : WaveFile) (y : Trace) (l : Nat) := word32 (scalar v y l 1526 49)
def maximum (v : WaveFile) (y : Trace) (l : Nat) := val v y l 1526 71
def logarithm (v : WaveFile) (y : Trace) (l : Nat) := val v y l 1521 5

-- Local instruction and transfer semantics in the dynamically
-- identified straight-line window. Every pc refers to a read before
-- that instruction. Keep raw 32-bit words for the +infinity arm.
structure Local (v : WaveFile) (y : Trace) (l : Nat) (δ : ℝ) : Prop where
  valid70 : ∀ j, j < 64 → finite (bits v y j 1500 70)
  perm0 : ∀ j, j < 64 → bits v y j 1503 5 = bits v y (bits v y j 1500 68 / 4 % 64) 1500 70
  add0 : ∀ j, j < 64 → val v y j 1504 5 =
    plus (val v y j 1500 70) (val v y j 1503 5)
  perm1 : bits v y l 1506 6 = bits v y (bits v y l 1504 69 / 4 % 64) 1504 5
  add1 : val v y l 1507 5 = plus (val v y l 1504 5) (val v y l 1506 6)
  finiteSum : finite (bits v y l 1507 5)
  cmp : bits v y l 1512 7 = bump (val v y l 1507 5)
  raise : val v y l 1515 5 = val v y l 1507 5 * 2^(bits v y l 1512 7)
  log : 0 < val v y l 1515 5 →
    |val v y l 1521 5 - log2 (val v y l 1515 5)| ≤ δ
  compensate : val v y l 1521 68 = adjust (val v y l 1507 5)
  fm0 : 0 < val v y l 1507 5 →
    val v y l 1526 68 = rn (c * val v y l 1521 5 + val v y l 1521 68)
  scaleWord : finite (scalar v y l 1526 49)
  maxWord : finite (bits v y l 1526 71)
  fm1 : 0 < val v y l 1507 5 →
    val v y l 1536 68 = rn (factor v y l * maximum v y l + val v y l 1526 68)
  valid : 0 < val v y l 1507 5 → finite (bits v y l 1536 68)
  choose : v l (1536::y) 328 =
    if val v y l 1507 5 = 0 then 0x7f800000 else bits v y l 1536 68

structure Issue (v : WaveFile) (y : Trace) (l : Nat) : Prop where
  lane : l < 16
  addr0 : ∀ j, j < 64 → bits v y j 1500 68 = NormalPath.offset j 32
  addr1 : bits v y l 1504 69 = NormalPath.offset l 16

variable {v : WaveFile} {y : Trace} {l : Nat} {δ : ℝ}

theorem tree (a : Issue v y l) (t : Local v y l δ) : val v y l 1507 5 = reduce (input v y) l := by
  have firstEq (j) (hj : j < 64) : val v y j 1504 5 = stage (input v y) j := by
    rw [t.add0 _ hj]
    have waveRead := t.perm0 j hj
    rw [a.addr0 _ hj] at waveRead
    unfold val
    rw [waveRead]
    rfl
  have second := t.perm1
  rw [a.addr1] at second
  have eq : val v y l 1506 6 = val v y (peer l 16) 1504 5 := congrArg word32 second
  rw [t.add1,eq,firstEq l (by have := a.lane; omega),
    firstEq (peer l 16) (by unfold peer; exact Nat.mod_lt _ (by decide))]
  rfl

def Post (v : WaveFile) (y : Trace) (l : Nat) (δ : ℝ) (w : Nat) :=
  let u := input v y
  let d := reduce u l
  (d = 0 → w = 0x7f800000) ∧
  (0 < d → finite w ∧ word32 w = result d (logarithm v y l) (factor v y l) (maximum v y l) ∧
    ∀ (z : Fin 129 → WithBot ℝ) (σ : ℝ), 0 < mass z →
      |word32 w - Real.log (mass z)| ≤
        radius u l z σ (logarithm v y l) (factor v y l) (maximum v y l) δ)

theorem post (a : Issue v y l) (t : Local v y l δ) : Post v y l δ (v l (1536::y) 328) := by
  unfold Post
  dsimp only
  rw [t.choose,tree a t]
  constructor
  · intro zero
    rw [ite_eq_left zero]
  intro hd
  have pd : 0 < val v y l 1507 5 := (tree a t).symm ▸ hd
  rw [ite_eq_right hd.ne']
  have eq : word32 (bits v y l 1536 68) =
      result (reduce (input v y) l) (logarithm v y l) (factor v y l) (maximum v y l) := by
    change val v y l 1536 68 = _
    rw [t.fm1 pd,t.fm0 pd,t.compensate,tree a t]
    rfl
  refine ⟨t.valid pd,eq,?_⟩
  intro z σ pos
  have raise : val v y l 1515 5 = lifted (reduce (input v y) l) := by
    rw [t.raise,t.cmp,tree a t]
    rfl
  have pg : 0 < val v y l 1515 5 := by rw [raise]; exact mul_pos hd (by positivity)
  have lg := t.log pg
  rw [raise] at lg
  rw [eq]
  exact compare σ hd pos lg

#print axioms post

open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash
open CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_launch_template

abbrev len (_ : Fin 1) := 129
abbrev Input := BatchAttn ℝ 1 2 1 128 len len
def keys (a : Input) (i : Fin 129) (h : Fin 2) :=
  univ.filter fun j => visible (a.problem 0) h i j = true
def z (a : Input) (i : Fin 129) (h : Fin 2) : Fin 129 → WithBot ℝ :=
  fun j => if !(visible (a.problem 0) h i j) then ⊥ else ↑(scores (a.problem 0) h i j)
def target (a : Input) (i : Fin 129) (h : Fin 2) :=
  ((flash_fwd_kernel_spec 1 2 1 128 len len).f_math () a).softmax_lse 0 h i

theorem causal (a : Input) (i : Fin 129) (h : Fin 2)
    (left : a.window_size_left < 0) (right : a.window_size_right = 0) :
    ∀ j, j ∈ keys a i h ↔ j ≤ i := by
  intro j
  simp [keys,visible,BatchAttn.problem,left,right,len]

set_option maxHeartbeats 1000000 in
theorem reference (a : Input) (i : Fin 129) (h : Fin 2) :
    0 < mass (z a i h) ∧ target a i h = ↑(Real.log (mass (z a i h))) := by
  have nonempty : (keys a i h).Nonempty := by
    refine ⟨i,?_⟩
    simp [keys,visible,len]
    omega
  have same : (univ.filter fun j => z a i h j ≠ ⊥) = keys a i h := by
    ext j
    simp [z,keys]
  have values : mass (z a i h) =
      ∑ j ∈ keys a i h, Real.exp (WithBot.unbotD 0 (z a i h j)) := by
    unfold mass
    rw [← same,sum_filter]
    apply sum_congr rfl
    intro j _
    unfold weight
    split <;> simp_all
  rw [values]
  refine ⟨sum_pos (fun _ _ => Real.exp_pos _) nonempty,?_⟩
  change (if (keys a i h).Nonempty then
      ↑(WithBot.unbotD 0 (if (univ.filter fun j => z a i h j ≠ ⊥).Nonempty then
        (↑(Real.log (∑ j ∈ univ.filter fun j => z a i h j ≠ ⊥,
          Real.exp (WithBot.unbotD 0 (z a i h j)))) : WithBot ℝ) else ⊥)) else (⊤ : WithTop ℝ)) = _
  rw [same]
  simp [nonempty]

def Against (v : WaveFile) (y : Trace) (l : Nat) (δ : ℝ) (w : Nat)
    (i : Fin 129) (h : Fin 2) :=
  ∀ a : Input, ∀ σ : ℝ,
    ∃ ref : ℝ, target a i h = ↑ref ∧
      (reduce (input v y) l = 0 → w = 0x7f800000 ∧ target a i h ≠ ⊤) ∧
      (0 < reduce (input v y) l → finite w ∧
        |word32 w - ref| ≤ radius (input v y) l (z a i h) σ
          (logarithm v y l) (factor v y l) (maximum v y l) δ)

theorem against {w} (p : Post v y l δ w) (i : Fin 129) (h : Fin 2) :
    Against v y l δ w i h := by
  intro a σ
  obtain ⟨pos,ref⟩ := reference a i h
  refine ⟨_,ref,fun zero => ⟨p.1 zero,by rw [ref]; simp⟩,?_⟩
  intro live
  exact ⟨(p.2 live).1,(p.2 live).2.2 _ σ pos⟩

#print axioms causal
#print axioms reference
#print axioms against


-- Observe the actual value at the latest PC 1635 for the same logs
-- that determine the matrix O. All VGPR reads are views into this
-- shared observation, not new free variables per intermediate.
def agree (v : WaveFile) (obs : OutputGrid.Values) (h z w : Nat) :=
  ∀ j, j < 64 → ∀ y r, r < 256 → v j y (256+r) = (obs h z w j y r 2).toNat

def Schedule (code : Raw.Code) :=
  ∃ g, Sync.graph code = some g ∧ OutputGrid.Ready code g .out ∧
  NormalPath.Coverage code ∧ NormalPath.operands code = true ∧
  ∀ logs, OutputGrid.Complete code g .out logs →
    ∀ base h i, ∀ (hh : h < 2) (hi : i < 129), base+1032 ≤ 2^64 →
      let z := CausalStatistic.block i
      let t := CausalStatistic.owner i
      let cursor := OutputGrid.scheduled logs h z t
      let lane := t%64
      ∃ pre, FinalCell.latest (· = 1635) cursor.hist = some (1635,pre) ∧
        ∀ (obs : OutputGrid.Values) (v : WaveFile) scc half flags on,
          agree v obs h z (t/64) →
          (∀ j, j < 64 → NormalPath.Index code g (v j) j) →
          StoreValue.Flags code g (cursor.pc::cursor.hist) →
          NormalPath.Branch code g (1635::pre) (v lane) scc →
          MaskOperands.Sem .out code g half flags on (v lane) →
          ∃ y word, (1536::y) <:+ pre ∧
            StoreValue.Window g .ordinary 1500 1536 y ∧
            CausalStatistic.image logs obs base (CausalStatistic.target base h i) = some word ∧
            ∀ δ, Local v y lane δ → Post v y lane δ word.toNat ∧
              Against v y lane δ word.toNat ⟨i,hi⟩ ⟨h,hh⟩

theorem scheduled {code labels} (stat : CausalStatistic.Contract code labels)
    (norm : NormalPath.Checked code) : Schedule code := by
  obtain ⟨g,hg,ready,_,_,_,_,_,_,_,each⟩ := stat
  obtain ⟨g',hg',_,data,links,_,coverage,select⟩ := norm
  obtain rfl := Option.some.inj (hg.symm.trans hg')
  refine ⟨g,hg,ready,coverage,data,?_⟩
  intro logs done base h i hh hi space z t cursor lane
  obtain ⟨_,_,_,_,_,pre,_,latest,image,arr,source⟩ := each logs done base h i hh hi space
  refine ⟨pre,latest,?_⟩
  intro obs v scc half flags on matchObs ix flag branch sem
  obtain ⟨y,suf,window,val⟩ := select _ _ _ _ _ _ branch sem arr (source flag)
  refine ⟨y,_,suf,window,image obs,?_⟩
  intro δ run
  have seen := matchObs lane (Nat.mod_lt _ (by decide)) pre 72 (by decide)
  change v lane pre 328 = _ at seen
  rw [← seen,val]
  have hl : lane < 16 := by unfold lane t CausalStatistic.owner; omega
  have lt : lane < 64 := by omega
  have addr : Issue v y lane := by
    refine ⟨hl,?_,?_⟩
    · intro j hj
      exact (NormalPath.addresses (ix j hj) links hj).1 _
        (window.1 1500 (by decide) (by decide)).1
    · exact (NormalPath.addresses (ix lane lt) links lt).2 _
        (window.1 1504 (by decide) (by decide)).1
  exact ⟨post addr run,against (post addr run) _ _⟩

#print axioms scheduled

-- The denominator is approximated, not assumed positive. A local
-- budget strictly below its ideal shifted mass rules out the +inf arm.
theorem margin {u : Nat → ℝ} {j : Nat} {z : Fin 129 → WithBot ℝ} {σ : ℝ}
    (small : gatherCost u j + residual u j z σ < mass z * Real.exp (-σ)) :
    0 < reduce u j := by
  have bound : |reduce u j - mass z * Real.exp (-σ)| ≤ gatherCost u j + residual u j z σ :=
    (abs_sub_le _ (gather (· + ·) (32,16) u j) _).trans (add_le_add (rounded _ _) le_rfl)
  linarith only [(abs_le.mp bound).1, small]

def test (j k : Nat) : ℝ := if k = j+16 then 2 else 1
theorem exactSums {j : Nat} (hj : j < 16) :
    gather plus (32,16) (test j) j = 5 ∧ gather plus (32,32) (test j) j = 4 := by
  have nums (n : ℕ) (hn : n < 2^24) : rn (n:ℝ) = n := Hcu.Masked.Packet.roundNat hn
  have r2 := nums 2 (by decide)
  have r3 := nums 3 (by decide)
  have r4 := nums 4 (by decide)
  have r5 := nums 5 (by decide)
  norm_num at r2 r3 r4 r5
  have e := NormalPath.indices j hj
  simp only [Prod.mk.injEq] at e
  obtain ⟨a,b,d,k⟩ := e
  rw [b] at d
  rw [a] at k
  norm_num [gather,plus,a,b,d,k,test,r2,r3,r4,r5]

-- No assumption on the two v_log outputs being the same or even
-- rounded in the same direction. A fault in the earlier permutation
-- may change the upstream partials too. This isolates the effect on
-- the final exchange while keeping the incoming four values fixed.
def Fault (code : Raw.Code) :=
  ∃ good bad, NormalPath.selectors code = some good ∧
    NormalPath.selectors (NormalPath.flip code) = some bad ∧
    ∀ j, j < 16 →
      let x := gather plus good (test j) j
      let y := gather plus bad (test j) j
      x = 5 ∧ y = 4 ∧
      ∀ scale a b ε η, |a - log2 (lifted x)| ≤ ε → |b - log2 (lifted y)| ≤ η →
        cost x a scale 0 ε + cost y b scale 0 η < 1/5 →
        result y b scale 0 < result x a scale 0

theorem fault {code} (ok : NormalPath.accepts code = true) : Fault code := by
  unfold NormalPath.accepts at ok
  cases hg : Sync.graph code with
  | none => simp [hg] at ok
  | some g =>
    simp only [hg,Option.any_some,NormalPath.check,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨_,a⟩,_⟩,_⟩,b⟩ := ok
    refine ⟨_,_,a,b,?_⟩
    intro j hj x y
    have exact := exactSums hj
    have ex : x = 5 := exact.1
    have ey : y = 4 := exact.2
    refine ⟨ex,ey,?_⟩
    intro scale va vb ε η ea eb small
    rw [ex] at ea
    rw [ey] at eb
    rw [ex,ey] at small ⊢
    have left := evaluation (scale:=scale) (mx:=0) (by norm_num : (0:ℝ) < 5) ea
    have right := evaluation (scale:=scale) (mx:=0) (by norm_num : (0:ℝ) < 4) eb
    rw [mul_zero,zero_add] at left right
    exact distinguish left right small

#print axioms margin
#print axioms fault

end Hcu.Attention.LogStatistic
end
