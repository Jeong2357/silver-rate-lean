-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ExponentialRankPad

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 1800000

/-- Actual nonnegative split excesses and the harmonic rank envelope reduce
the complete Abel budget to an endpoint potential and one logarithm. -/
theorem actual_rank_window_budget (n a K : ℕ) (h : Fin n → ℝ) (B Λ δ W U : ℝ)
    (haK : a<K) (hKn : K ≤ n) (hB : 2 ≤ B) (hΛ : 2 ≤ Λ) (hδ : 0 ≤ δ) (hW : 0 ≤ W)
    (habove : ∀ i : Fin n, i.val<K → B < rankedValue n h i)
    (henv : ∀ i : Fin n, a ≤ i.val → ((i.val : ℝ)+1)*(rankedValue n h i)^Silver.nu ≤ W)
    (hφ : ∀ s : ℝ, 0 ≤ s → ArcCost.phi s ≤ (1+δ)*(s+B))
    (herror : Problem.worstCase (List.ofFn h) ≤ ENNReal.ofReal (1/(2*Λ)))
    (hlog : Real.log ((K : ℝ)/((a : ℝ)+1)) ≤ U) :
    rankPaddedPotential n h a B Λ-Silver.coefficient*rankPaddedWeight n h a B*
      (rankPaddedLog n h a B Λ-Real.log Λ) ≤
      rankPaddedPotential n h K B Λ+Silver.coefficient*δ*W*(2+U) := by
  let m := K-a-1
  have hs : a+m+1=K := by dsimp [m]; omega
  have ham : a+m<n := by omega
  have hlast : B < rankedValue n h ⟨a+m,ham⟩ := habove _ (by change a+m<K; omega)
  have hb := actual_rank_abel_budget n a m h B Λ δ ham hB hΛ hδ hlast hφ herror
  have hd := actual_rank_drift_bound n a m h B W ham (by linarith) hW hlast.le henv
  have hE : 0 ≤ ∑ j ∈ Finset.range (m+1),rankPaddedExcess n h (a+j) B Λ := by
    apply Finset.sum_nonneg
    intro j hj
    have hjK : a+j<K := by have := Finset.mem_range.mp hj; omega
    have hjn : a+j<n := hjK.trans_le hKn
    exact rankPaddedExcess_nonnegative n (a+j) h B Λ hjn hB (by linarith) (habove _ (by exact hjK))
  rw [hs] at hb hd
  push_cast at hd
  have hD : ((a : ℝ)+2)*rankPaddedWeight n h a B+
      (∑ j ∈ Finset.range m,rankPaddedWeight n h (a+j+1) B) ≤ W*(2+U) := by
    have hm := mul_le_mul_of_nonneg_left hlog hW
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hD (mul_nonneg Silver.coefficient_positive.le hδ)
  nlinarith

end
end SilverAudit.Bands
