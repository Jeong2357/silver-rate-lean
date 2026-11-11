-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CounterexampleFloor

namespace SilverAudit.Bands
open Capacity
noncomputable section
set_option maxHeartbeats 1600000

/-- The capacity estimate bounds every individual step of an actual signed
schedule whose worst-case error is quantitatively small. -/
theorem exists_step_bound (a : ℝ) (ha : 0 < a) (haν : a < Silver.nu) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, ∀ h : Fin n → ℝ, ∀ Λ : ℝ, 2 ≤ Λ →
      Problem.worstCase (List.ofFn h) ≤ ENNReal.ofReal (1/(2*Λ)) → ∀ j : Fin n,
      max (h j) 0 ≤ 2+(K*((n : ℝ)+1+(1+Λ)^a)^(1/a))^2/Λ := by
  obtain ⟨K,hK,hcap⟩ := capacity_real_bound a ha haν
  refine ⟨K,hK,fun n h Λ hΛ herror j => ?_⟩
  have hΛ0 : 0 < Λ := by linarith
  have hbase : 0 < (n : ℝ)+1+(1+Λ)^a := by positivity
  have hB : 0 < K*((n : ℝ)+1+(1+Λ)^a)^(1/a) := mul_pos hK (Real.rpow_pos_of_pos hbase _)
  by_cases hj : 2 < h j
  · let positive : Fin n → ℝ := fun i => max (h i) 0
    have hh : ∀ i, 0 ≤ positive i := fun i => le_max_right _ _
    have hpj : positive j=h j := max_eq_left (by linarith)
    let S := checkpointSplit n positive j
    have hmin := minimum_checkpoint_bound n positive j Λ hh (by simpa [hpj] using hj) (by linarith) S
    have hfloor := small_error_minimum_floor n h Λ hΛ herror
    have hL := hcap S.leftSize 0 le_rfl
    have hR := hcap S.rightSize Λ (by linarith)
    have hl : (S.leftSize : ℝ) ≤ n := by exact_mod_cast (show S.leftSize ≤ n by have := S.sizes; omega)
    have hr : (S.rightSize : ℝ) ≤ n := by exact_mod_cast (show S.rightSize ≤ n by have := S.sizes; omega)
    have hpow1 : 1 ≤ (1+Λ)^a := Real.one_le_rpow (by linarith) ha.le
    norm_num only [add_zero,Real.one_rpow] at hL
    have hLb := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (by positivity : 0 ≤ (S.leftSize : ℝ)+1+1)
      (by linarith : (S.leftSize : ℝ)+1+1 ≤ (n : ℝ)+1+(1+Λ)^a) (by positivity : 0 ≤ 1/a)) hK.le
    have hRb := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (by positivity : 0 ≤ (S.rightSize : ℝ)+1+(1+Λ)^a)
      (by linarith : (S.rightSize : ℝ)+1+(1+Λ)^a ≤ (n : ℝ)+1+(1+Λ)^a) (by positivity : 0 ≤ 1/a)) hK.le
    have hLc := hL.trans hLb
    have hRc := hR.trans hRb
    have hproduct := mul_le_mul hLc hRc (capacityValue_positive _ Λ (by linarith)).le hB.le
    have hfloorProduct := mul_le_mul_of_nonneg_right hfloor (show 0 ≤ positive j-2 by rw [hpj]; linarith)
    have hprod : Λ*(h j-2) ≤ (K*((n : ℝ)+1+(1+Λ)^a)^(1/a))^2 := by
      rw [hpj] at hmin hfloorProduct
      nlinarith
    have hstep : h j-2 ≤ (K*((n : ℝ)+1+(1+Λ)^a)^(1/a))^2/Λ :=
      (le_div_iff₀ hΛ0).mpr (by nlinarith)
    rw [max_eq_left (by linarith : 0 ≤ h j)]
    linarith
  · have hm : max (h j) 0 ≤ 2 := max_le (le_of_not_gt hj) (by norm_num)
    have hnonneg : 0 ≤ (K*((n : ℝ)+1+(1+Λ)^a)^(1/a))^2/Λ := div_nonneg (sq_nonneg _) hΛ0.le
    linarith

end
end SilverAudit.Bands
