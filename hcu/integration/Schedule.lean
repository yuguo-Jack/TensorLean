import CUDA.flash_attention_3.src.hopper.flash_prepare_scheduler
import CuTe.flash_attention_4.src.flash_attn.cute.prepare_scheduler
import CuTe.flash_attention_4.src.flash_attn.cute.cu_blocks_kernel
import CuTe.flash_attention_4.src.flash_attn.cute.compute_block_sparsity

noncomputable section
namespace Hcu.Schedule
open Spec Finset
open CuTe.flash_attention_4.src.flash_attn.cute.cu_blocks_kernel
open CuTe.flash_attention_4.src.flash_attn.cute.compute_block_sparsity
open CUDA.flash_attention_3.src.hopper.flash_prepare_scheduler
open CuTe.flash_attention_4.src.flash_attn.cute.prepare_scheduler

variable {B H M N : ℕ}

/-- A prefix of arbitrary costs, including empty rows and zero splits. -/
def before (f : Fin B → ℕ) (k : Fin (B+1)) :=
  ∑ i : Fin B with i.val < k.val, f i

theorem step (f : Fin B → ℕ) (b : Fin B) :
    before f b.succ = before f b.castSucc + f b := by
  have sets : (univ.filter (fun i : Fin B => i.val < b.succ.val)) =
      insert b (univ.filter (fun i : Fin B => i.val < b.castSucc.val)) := by
    ext i
    simp [Fin.ext_iff]
    omega
  unfold before
  rw [sets,sum_insert (by simp), Nat.add_comm]

theorem apart (f : Fin B → ℕ) (a b : Fin B) (lt : a < b) :
    before f a.castSucc + f a ≤ before f b.castSucc := by
  rw [← step]
  apply sum_le_sum_of_subset_of_nonneg
  · intro i h
    simp at h ⊢
    omega
  · intros
    exact Nat.zero_le _

theorem batches (m tile : ℕ) (x : CuSeqlensToBlocksKernel_In B)
    (s : Tensor ℕ [B]) (splits : x.mNumSplits = some s) :
    let y := (CuSeqlensToBlocksKernel_spec B tile m).f_math () x
    let f := numBlocks tile m x
    let g := fun b => f b * s (entryOf x b)
    y.mCuSplitsBlocks = some (before g) ∧
    (∀ b : Fin B, y.mCuBlocks b.succ = y.mCuBlocks b.castSucc + f b ∧
      before g b.succ = before g b.castSucc + g b) ∧
    (∀ a b : Fin B, a < b → y.mCuBlocks a.castSucc + f a ≤ y.mCuBlocks b.castSucc ∧
      before g a.castSucc + g a ≤ before g b.castSucc) := by
  intro y f g
  refine ⟨?_,fun b => ⟨step f b,step g b⟩,fun a b h => ⟨apart f a b h,apart g a b h⟩⟩
  simp [y,CuSeqlensToBlocksKernel_spec,splits,g,f]
  rfl

section
variable (x : Tensor Bool [B,H,M,N]) (b : Fin B) (h : Fin H) (q : Fin M)

theorem strict (i j : Fin N) (lt : i < j) (active : x b h q i = true) :
    kindRank x b h q i < kindRank x b h q j := by
  unfold kindRank
  apply sum_lt_sum
  · intro k _
    by_cases a : x b h q k = true
    · simp only [a,and_true]
      split_ifs <;> omega
    · simp [a]
  · exact ⟨i,mem_univ _,by simp [active,show i.val < j.val from lt]⟩

theorem compact (i : Fin N) (active : x b h q i = true) :
    kindRank x b h q i < kindCount x b h q ∧
    kindAt x b h q (kindRank x b h q i) = (i.val : ℤ) := by
  constructor
  · unfold kindRank kindCount
    apply sum_lt_sum
    · intro k _
      by_cases a : x b h q k = true
      · simp [a]
        split <;> omega
      · simp [a]
    · exact ⟨i,mem_univ _,by simp [active]⟩
  · unfold kindAt
    rw [sum_eq_single i]
    · simp [active]
    · intro j _ ne
      apply ite_eq_right
      rintro ⟨hj,eq⟩
      rcases lt_or_gt_of_ne ne with lt|gt
      · exact (strict x b h q j i lt hj).ne eq
      · exact (strict x b h q i j gt active).ne eq.symm
    · simp
end

-- The first list is always written, even if the optional full-block
-- output is disabled. The other ranks retain the original buffer.
theorem sparse (L K t u : ℕ) (mask : Fin B → Fin H → Fin L → Fin K → Bool)
    (s : BlockSparsityKernel_State B H (Tensor.cdiv L t) (Tensor.cdiv K u))
    (x : BlockSparsityKernel_In) (b : Fin B) (h : Fin H)
    (q : Fin (Tensor.cdiv L t)) (k r : Fin (Tensor.cdiv K u)) :
    let a := (blockKinds L K t u mask).1
    let y := (BlockSparsityKernel_spec B H L K t u mask).f_machine s x
    (a b h q k = true → kindRank a b h q k = r.val →
      y.mask_block_idx b h q r = (k.val : ℤ)) ∧
    (kindCount a b h q ≤ r.val → y.mask_block_idx b h q r = s.mask_block_idx b h q r) := by
  intro a y
  change (a b h q k = true → kindRank a b h q k = r.val →
    (if r.val < kindCount a b h q then kindAt a b h q r.val else s.mask_block_idx b h q r) = _) ∧
    (_ → (if r.val < kindCount a b h q then kindAt a b h q r.val else s.mask_block_idx b h q r) = _)
  constructor
  · intro active rank
    obtain ⟨bound,atRank⟩ := compact a b h q k active
    rw [← rank,ite_eq_left bound,atRank]
  · intro past
    exact ite_eq_right (Nat.not_lt.mpr past)

-- Both versions use ceil(n / t) blocks. Every real row belongs to one
-- of them, and the start of even the last scheduled block is in range.
def Partition (n t k : ℕ) : Prop := ∀ i : ℕ, i < k ↔ i*t < n

theorem ceilBlocks (n t : ℕ) (pos : 0 < t) : Partition n t ((n+t-1)/t) := by
  intro i
  rw [Nat.lt_div_iff_mul_lt] <;> omega

theorem v3 (x : PrepareVarlen_In B) (s : PrepareVarlen_State B)
    (p : 0 < x.kBlockM) (q : 0 < x.kBlockN) (u : x.«Sort» = false) (b : Fin B) :
    let y := (prepare_varlen_num_blocks_kernel_spec B).f_machine s x
    let n := if x.packgqa then x.seqlen_q b * x.qhead_per_khead else x.seqlen_q b
    Partition n x.kBlockM (y.num_m_blocks b).toNat ∧
      Partition (x.seqlen_k b) x.kBlockN
        (CUDA.flash_attention_3.src.hopper.flash_prepare_scheduler.numNBlocks x b) ∧
      y.tile_count_semaphore = s.tile_count_semaphore.map (fun _ => 0) := by
  intro y n
  refine ⟨?_,ceilBlocks _ _ q,rfl⟩
  simp only [y,prepare_varlen_num_blocks_kernel_spec,atPosition,u,Bool.false_eq_true,↓reduceIte,Int.toNat_natCast]
  exact ceilBlocks n _ p

theorem v4 (x : FlashPrepareScheduler_In B) (s : FlashPrepareScheduler_State B)
    (a : Tensor ℤ [B]) (present : s.num_m_blocks = some a)
    (p : 0 < M) (q : 0 < N) :
    let y := (FlashPrepareScheduler_spec B M N).f_machine s x
    ∃ z, y.num_m_blocks = some z ∧
      y.tile_count_semaphore = s.tile_count_semaphore.map (fun _ => 0) ∧
      ∀ b : Fin B,
        Partition (if x.packgqa then x.seqlen_q b * x.qhead_per_khead else x.seqlen_q b) M (z b).toNat ∧
        Partition (x.seqlen_k b) N
          (CuTe.flash_attention_4.src.flash_attn.cute.prepare_scheduler.numNBlocks N x b) := by
  intro y
  refine ⟨fun b => (CuTe.flash_attention_4.src.flash_attn.cute.prepare_scheduler.numMBlocks M x b : ℤ),?_,rfl,?_⟩
  · simp [y,FlashPrepareScheduler_spec,present]
  intro b
  simp only [Int.toNat_natCast]
  exact ⟨ceilBlocks _ _ p,ceilBlocks _ _ q⟩

end Hcu.Schedule
#print axioms Hcu.Schedule.v3
#print axioms Hcu.Schedule.v4
#print axioms Hcu.Schedule.batches
#print axioms Hcu.Schedule.compact
#print axioms Hcu.Schedule.sparse
