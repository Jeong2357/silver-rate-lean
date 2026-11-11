-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RankWindowWeights

namespace SilverAudit.Bands
open Set
noncomputable section
set_option maxHeartbeats 2000000

theorem actual_rank_window_weights (n a : ℕ) (h : Fin n → ℝ) (B L H W : ℝ) (S : Finset (Fin n))
    (hB : 0 ≤ B) (hLH : L ≤ H) (hW : 0 ≤ W) (hstart : ∀ i ∈ S,a ≤ i.val)
    (hpositive : ∀ i ∈ S,B < rankedValue n h i)
    (hwindow : ∀ i ∈ S,Real.log (rankedValue n h i-B) ∈ Icc L H)
    (henv : ∀ i : Fin n,a ≤ i.val → ((i.val : ℝ)+1)*(rankedValue n h i)^Silver.nu ≤ W) :
    (∑ i ∈ S,rankPaddedWeight n h i.val B) ≤ Real.exp Silver.nu*W*(H-L+1) := by
  let y := fun i => Real.log (rankedValue n h i-B)
  have heq : ∀ i ∈ S,Real.exp (Silver.nu*y i)=rankPaddedWeight n h i.val B := by
    intro i hi
    unfold rankPaddedWeight
    rw [rankAt,dif_pos i.isLt,Real.rpow_def_of_pos (sub_pos.mpr (hpositive i hi))]
    dsimp only [y]
    congr 1
    ring
  have henvY : ∀ i ∈ S,((i.val : ℝ)+1)*Real.exp (Silver.nu*y i) ≤ W := by
    intro i hi
    rw [heq i hi]
    unfold rankPaddedWeight
    rw [rankAt,dif_pos i.isLt]
    have hp := Real.rpow_le_rpow (sub_nonneg.mpr (hpositive i hi).le)
      (show rankedValue n h i-B ≤ rankedValue n h i by linarith) Silver.nu_positive.le
    exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans (henv i (hstart i hi))
  have hh := logarithmic_rank_window_bound n S y L H W hLH hW hwindow henvY
  have hsum := Finset.sum_congr rfl heq
  rw [hsum] at hh
  exact hh

end
end SilverAudit.Bands
