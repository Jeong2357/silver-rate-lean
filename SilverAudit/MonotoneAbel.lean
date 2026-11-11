-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.PointwiseLemma
import Mathlib.Algebra.BigOperators.Module

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 1800000

theorem prefix_abel_identity (c f : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range (m+1),f j*c j)=
      f m*(∑ j ∈ Finset.range (m+1),c j)+
      ∑ j ∈ Finset.range m,(f j-f (j+1))*(∑ i ∈ Finset.range (j+1),c i) := by
  have hh := Finset.sum_range_by_parts f c (m+1)
  simp only [Nat.add_sub_cancel,smul_eq_mul] at hh
  have hs : (∑ i ∈ Finset.range m,(f (i+1)-f i)*(∑ j ∈ Finset.range (i+1),c j))=
      -(∑ i ∈ Finset.range m,(f i-f (i+1))*(∑ j ∈ Finset.range (i+1),c j)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs,sub_neg_eq_add] at hh
  exact hh

/-- A decreasing nonnegative kernel preserves a uniform bound on partial sums.
This supplies the finite bounded-variation estimate needed by the integral lemma. -/
theorem monotone_abel_bound (c f : ℕ → ℝ) (m : ℕ) (A : ℝ)
    (hprefix : ∀ j : ℕ,j ≤ m+1 → |∑ i ∈ Finset.range j,c i| ≤ A)
    (hf : ∀ j : ℕ,j ≤ m → 0 ≤ f j)
    (hmono : ∀ j : ℕ,j < m → f (j+1) ≤ f j) :
    |∑ j ∈ Finset.range (m+1),f j*c j| ≤ A*f 0 := by
  have hend : |f m*(∑ j ∈ Finset.range (m+1),c j)| ≤ f m*A := by
    rw [abs_mul,abs_of_nonneg (hf m le_rfl)]
    exact mul_le_mul_of_nonneg_left (hprefix (m+1) le_rfl) (hf m le_rfl)
  have hterms :
      (∑ j ∈ Finset.range m,|(f j-f (j+1))*(∑ i ∈ Finset.range (j+1),c i)|) ≤
        ∑ j ∈ Finset.range m,(f j-f (j+1))*A := by
    apply Finset.sum_le_sum
    intro j hj
    have hjm := Finset.mem_range.mp hj
    have hd : 0 ≤ f j-f (j+1) := sub_nonneg.mpr (hmono j hjm)
    rw [abs_mul,abs_of_nonneg hd]
    exact mul_le_mul_of_nonneg_left (hprefix (j+1) (by omega)) hd
  have htel : (∑ j ∈ Finset.range m,(f j-f (j+1))*A)=(f 0-f m)*A := by
    rw [← Finset.sum_mul,sum_state_differences]
  rw [prefix_abel_identity]
  calc
    _ ≤ |f m*(∑ j ∈ Finset.range (m+1),c j)|+
        |∑ j ∈ Finset.range m,(f j-f (j+1))*(∑ i ∈ Finset.range (j+1),c i)| := abs_add_le _ _
    _ ≤ f m*A+(∑ j ∈ Finset.range m,|(f j-f (j+1))*(∑ i ∈ Finset.range (j+1),c i)|) :=
      add_le_add hend (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ f m*A+(f 0-f m)*A := add_le_add le_rfl (hterms.trans_eq htel)
    _ = A*f 0 := by ring

end
end SilverAudit.Bands
