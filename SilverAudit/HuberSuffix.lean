-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GlueLemma
import SilverAudit.ProblemRealization

namespace SilverAudit.Huber
open Set
noncomputable section
set_option maxHeartbeats 800000
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def axis : Moreau.SplitSpace F := WithLp.toLp 2 (1,0)

theorem axis_inner : inner ℝ (axis (F := F)) axis=1 := by
  change inner ℝ (1 : ℝ) 1+inner ℝ (0 : F) 0=1
  simp

theorem axis_scalar_inner (a b : ℝ) : inner ℝ (a • axis (F := F)) (b • axis)=a*b := by
  rw [real_inner_smul_left,real_inner_smul_right,axis_inner,mul_one]

def prefixSum (n : ℕ) (steps : Fin n → ℝ) (t : Fin (n+1)) : ℝ :=
  ((List.ofFn steps).take t.val).sum

theorem prefixSum_zero (n : ℕ) (steps : Fin n → ℝ) : prefixSum n steps 0=0 := by simp [prefixSum]

theorem prefixSum_succ (n : ℕ) (steps : Fin n → ℝ) (t : Fin n) :
    prefixSum n steps t.succ=prefixSum n steps t.castSucc+steps t := by
  unfold prefixSum
  rw [Fin.val_succ,List.take_succ_eq_append_getElem (by simpa using t.isLt),List.sum_append,List.sum_singleton]
  simp only [List.getElem_ofFn,Fin.val_castSucc]

theorem prefixSum_le (n : ℕ) (steps : Fin n → ℝ) (t : Fin (n+1)) :
    prefixSum n steps t ≤ SignedIntervals.prefixMax (List.ofFn steps) := by
  apply SignedIntervals.prefix_sum_le_prefixMax
  exact ⟨(List.ofFn steps).drop t.val,List.take_append_drop _ _⟩

def slope (n : ℕ) (steps : Fin n → ℝ) : ℝ := (1+2*SignedIntervals.prefixMax (List.ofFn steps))⁻¹

theorem slope_positive (n : ℕ) (steps : Fin n → ℝ) : 0 < slope n steps := by
  unfold slope
  have hm := SignedIntervals.prefixMax_nonneg (List.ofFn steps)
  positivity

theorem slope_identity (n : ℕ) (steps : Fin n → ℝ) :
    slope n steps*(1+2*SignedIntervals.prefixMax (List.ofFn steps))=1 := by
  unfold slope
  apply inv_mul_cancel₀
  have hm := SignedIntervals.prefixMax_nonneg (List.ofFn steps)
  positivity

def proximalScalar (n : ℕ) (steps : Fin n → ℝ) (t : Fin (n+1)) : ℝ :=
  1-slope n steps*prefixSum n steps t-slope n steps

theorem proximalScalar_nonnegative (n : ℕ) (steps : Fin n → ℝ) (t : Fin (n+1)) :
    0 ≤ proximalScalar n steps t := by
  have hsum := prefixSum_le n steps t
  have hδ := slope_positive n steps
  have hm := SignedIntervals.prefixMax_nonneg (List.ofFn steps)
  have hid := slope_identity n steps
  unfold proximalScalar
  nlinarith [mul_nonneg hδ.le hm,mul_le_mul_of_nonneg_left hsum hδ.le]

/-- Actual compatible positive-source data for the one-sided Huber suffix,
valid for arbitrary signed steps and the empty suffix. -/
def suffixData (n : ℕ) (steps : Fin n → ℝ) : Trajectory.Data (Moreau.SplitSpace F) n where
  x t := (1-slope n steps*prefixSum n steps t) • axis
  z t := proximalScalar n steps t • axis
  g t := slope n steps • axis
  d t := slope n steps*proximalScalar n steps t
  steps := steps
  split t := by unfold proximalScalar; module
  update t := by rw [prefixSum_succ]; module
  nonnegative t := mul_nonneg (slope_positive n steps).le (proximalScalar_nonnegative n steps t)
  origin t := by rw [axis_scalar_inner]
  supports t s := by
    rw [← sub_smul,axis_scalar_inner]
    ring_nf
    rfl

theorem suffix_source (n : ℕ) (steps : Fin n → ℝ) : (suffixData (F := F) n steps).x 0=axis := by
  change (1-slope n steps*prefixSum n steps 0) • axis=axis
  rw [prefixSum_zero,mul_zero,sub_zero,one_smul]

theorem suffix_positive (n : ℕ) (steps : Fin n → ℝ) (t : Fin (n+1)) :
    0 ≤ ((suffixData (F := F) n steps).z t).ofLp.1 ∧
    0 ≤ ((suffixData (F := F) n steps).g t).ofLp.1 := by
  change 0 ≤ proximalScalar n steps t*1 ∧ 0 ≤ slope n steps*1
  simpa only [mul_one] using And.intro (proximalScalar_nonnegative n steps t) (slope_positive n steps).le

theorem suffix_final_lower (n : ℕ) (steps : Fin n → ℝ) :
    slope n steps ≤ 2*((suffixData (F := F) n steps).d (Fin.last n)+
      ‖(suffixData (F := F) n steps).g (Fin.last n)‖^2/2) := by
  have hδ := slope_positive n steps
  have hsum := prefixSum_le n steps (Fin.last n)
  have hid := slope_identity n steps
  have hid2 := congrArg (fun a : ℝ => slope n steps*a) hid
  have hnorm : ‖slope n steps • axis (F := F)‖^2=(slope n steps)^2 := by
    rw [← real_inner_self_eq_norm_sq,axis_scalar_inner]
    ring
  change slope n steps ≤ 2*(slope n steps*proximalScalar n steps (Fin.last n)+‖slope n steps • axis (F := F)‖^2/2)
  rw [hnorm]
  unfold proximalScalar
  nlinarith [mul_le_mul_of_nonneg_left hsum (sq_nonneg (slope n steps))]

end
end SilverAudit.Huber
