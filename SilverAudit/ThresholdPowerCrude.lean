-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.UpperCutPower

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 3200000

theorem threshold_tail_crude (n K : ℕ) (h : Fin n → ℝ) (θ : ℝ)
    (hθ : 0 ≤ θ) (hT : ThresholdPrefix n h θ K) :
    (∑ j ∈ Finset.Ico K n,rankAt n (rankedValue n h) j) ≤ (n : ℝ)*θ := by
  calc
    _ ≤ ∑ _j ∈ Finset.Ico K n,θ := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hjK,hjn⟩ := Finset.mem_Ico.mp hj
      rw [rankAt,dif_pos hjn]
      exact hT.remaining_le ⟨j,hjn⟩ hjK
    _ = ((n-K : ℕ) : ℝ)*θ := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n K) hθ

/-- A uniform terminal-cut bound from the literal signed gaps and their
unselected steps. The number of gaps is bounded by the actual input length. -/
theorem threshold_power_crude (n K : ℕ) (h : Fin n → ℝ) (θ Λ : ℝ)
    (hn : 0<n) (hθ : 2<θ) (hΛ : 0 ≤ Λ) (hT : ThresholdPrefix n h θ K) :
    rankPaddedPotential n h K 1 Λ ≤
      ((2:ℝ)^(1-Silver.nu)+2)*(n : ℝ)*θ^Silver.nu+Λ^Silver.nu := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hθ0 : 0 < θ := by linarith
  have hν : 0 ≤ 1-Silver.nu := by linarith [Silver.nu_lt_one]
  have hK : (K : ℝ)+1 ≤ 2*(n : ℝ) := by
    have hKn : (K : ℝ) ≤ n := by exact_mod_cast hT.length_le
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have htail := threshold_tail_crude n K h θ hθ0.le hT
  have hpot := rankPaddedPotential_upper n K h 1 Λ hT.length_le
    (fun i hi => hθ.trans_le (hT.selected_ge i hi)) (by norm_num) hΛ
  have hpower := mul_le_mul
    (Real.rpow_le_rpow (by positivity : 0 ≤ (K : ℝ)+1) hK hν)
    (Real.rpow_le_rpow (by
      apply Finset.sum_nonneg
      intro j hj
      rw [rankAt,dif_pos (Finset.mem_Ico.mp hj).2]
      exact rankedValue_nonnegative n h _) htail Silver.nu_positive.le)
    (Real.rpow_nonneg (by
      apply Finset.sum_nonneg
      intro j hj
      rw [rankAt,dif_pos (Finset.mem_Ico.mp hj).2]
      exact rankedValue_nonnegative n h _) Silver.nu)
    (Real.rpow_nonneg (by positivity : 0 ≤ 2*(n : ℝ)) (1-Silver.nu))
  have heq : (2*(n : ℝ))^(1-Silver.nu)*((n : ℝ)*θ)^Silver.nu=
      (2:ℝ)^(1-Silver.nu)*(n : ℝ)*θ^Silver.nu := by
    rw [Real.mul_rpow (by norm_num) hn0.le,Real.mul_rpow hn0.le hθ0.le]
    have hnid : (n : ℝ)^(1-Silver.nu)*(n : ℝ)^Silver.nu=(n : ℝ) := by
      rw [← Real.rpow_add hn0,sub_add_cancel,Real.rpow_one]
    calc
      _ = (2:ℝ)^(1-Silver.nu)*((n : ℝ)^(1-Silver.nu)*(n : ℝ)^Silver.nu)*θ^Silver.nu := by ring
      _ = _ := by rw [hnid]
  rw [heq] at hpower
  have hθpow : 1 ≤ θ^Silver.nu := Real.one_le_rpow (by linarith) Silver.nu_positive.le
  have hpad : (K : ℝ)+1 ≤ 2*(n : ℝ)*θ^Silver.nu := by nlinarith
  simp only [Real.one_rpow,mul_one] at hpot
  nlinarith only [hpot,hpower,hpad]

end
end SilverAudit.Bands
