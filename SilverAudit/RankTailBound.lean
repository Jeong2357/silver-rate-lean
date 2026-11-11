-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RankTailSeries

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 1600000

theorem nu_mul_exponent : Silver.nu*Problem.silverExponent=1 := by
  rw [Silver.nu_is_inverse_exponent]
  exact inv_mul_cancel₀ silverExponent_positive.ne'

theorem silverExponent_gt_one : 1 < Problem.silverExponent := by
  have hν := Silver.nu_lt_one
  have hm := mul_pos silverExponent_positive (sub_pos.mpr hν)
  nlinarith [nu_mul_exponent]

/-- The weak rank-power envelope gives an actual pointwise step bound. -/
theorem rank_point_bound (a j W : ℝ) (ha : 0 ≤ a) (hj : 0 < j)
    (hW : j*a^Silver.nu ≤ W) : a ≤ W^Problem.silverExponent*j^(-Problem.silverExponent) := by
  have hW0 : 0 ≤ W := (mul_nonneg hj.le (Real.rpow_nonneg ha _)).trans hW
  have hdiv : a^Silver.nu ≤ W/j := (le_div_iff₀ hj).mpr (by nlinarith)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg ha _) hdiv silverExponent_positive.le
  rw [← Real.rpow_mul ha,nu_mul_exponent,Real.rpow_one,
    Real.div_rpow hW0 hj.le] at hpow
  simpa only [Real.rpow_neg hj.le,div_eq_mul_inv] using hpow

/-- The full finite rank tail bound, with an explicit universal coefficient. -/
theorem rank_tail_bound (n K : ℕ) (a : Fin n → ℝ) (W : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hWnonneg : 0 ≤ W) (hW : ∀ i : Fin n, K ≤ i.val → ((i.val : ℝ)+1)*(a i)^Silver.nu ≤ W) :
    ∑ j ∈ Finset.Ico K n, rankAt n a j ≤
      (Problem.silverExponent/(Problem.silverExponent-1))*W^Problem.silverExponent*((K : ℝ)+1)^(1-Problem.silverExponent) := by
  have hpoint : ∀ j ∈ Finset.Ico K n,
      rankAt n a j ≤ W^Problem.silverExponent*((j : ℝ)+1)^(-Problem.silverExponent) := by
    intro j hj
    have hjn := (Finset.mem_Ico.mp hj).2
    rw [rankAt,dif_pos hjn]
    exact rank_point_bound (a ⟨j,hjn⟩) ((j : ℝ)+1) W (ha _) (by positivity) (hW ⟨j,hjn⟩ (Finset.mem_Ico.mp hj).1)
  by_cases hKn : K < n
  · have hW0 : 0 ≤ W := by
      have h := hW ⟨K,hKn⟩ le_rfl
      exact (mul_nonneg (by positivity) (Real.rpow_nonneg (ha _) _)).trans h
    have hsum := Finset.sum_le_sum hpoint
    rw [← Finset.mul_sum] at hsum
    have hseries := rank_tail_series Problem.silverExponent silverExponent_gt_one K n
    have hm := mul_le_mul_of_nonneg_left hseries (Real.rpow_nonneg hW0 Problem.silverExponent)
    nlinarith
  · rw [Finset.Ico_eq_empty_of_le (le_of_not_gt hKn),Finset.sum_empty]
    exact mul_nonneg (mul_nonneg (div_nonneg silverExponent_positive.le (by linarith [silverExponent_gt_one]))
      (Real.rpow_nonneg hWnonneg _)) (Real.rpow_nonneg (by positivity) _)

end
end SilverAudit.Bands
