-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RankPotentialCollapse

namespace SilverAudit.Bands
open Set
noncomputable section
set_option maxHeartbeats 1800000

theorem harmonic_rank_interval (A B : ℕ) (hA : 1 ≤ A) (hAB : A ≤ B) :
    (∑ j ∈ Finset.Ico A B, 1/((j : ℝ)+1)) ≤ Real.log ((B : ℝ)/(A : ℝ)) := by
  have hAR : 0 < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  have hBR : 0 < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hanti : AntitoneOn (fun x : ℝ => 1/x) (Icc (A : ℝ) B) := by
    intro x hx y hy hxy
    exact one_div_le_one_div_of_le (hAR.trans_le hx.1) hxy
  have hh := hanti.sum_le_integral_Ico hAB
  rw [integral_one_div_of_pos hAR hBR] at hh
  simpa only [Nat.cast_add,Nat.cast_one] using hh

theorem rank_weight_harmonic_bound (A B : ℕ) (W : ℝ) (w : ℕ → ℝ) (hA : 1 ≤ A) (hAB : A ≤ B)
    (hW : 0 ≤ W) (henv : ∀ j ∈ Finset.Ico A B, ((j : ℝ)+1)*w j ≤ W) :
    (∑ j ∈ Finset.Ico A B,w j) ≤ W*Real.log ((B : ℝ)/(A : ℝ)) := by
  have hpoint : ∀ j ∈ Finset.Ico A B, w j ≤ W/((j : ℝ)+1) := by
    intro j hj
    exact (le_div_iff₀ (by positivity : 0 < (j : ℝ)+1)).mpr (by nlinarith [henv j hj])
  have hsum := Finset.sum_le_sum hpoint
  have hfact : (∑ j ∈ Finset.Ico A B,W/((j : ℝ)+1))=W*(∑ j ∈ Finset.Ico A B,1/((j : ℝ)+1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hfact] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_left (harmonic_rank_interval A B hA hAB) hW)

end
end SilverAudit.Bands
