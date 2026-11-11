-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CutFloor

namespace SilverAudit.Capacity
noncomputable section
set_option maxHeartbeats 1600000

theorem capacity_real_bound (a : ℝ) (ha : 0 < a) (haν : a < Silver.nu) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, ∀ Λ : ℝ, 0 ≤ Λ →
      capacityValue n Λ ≤ K*((n : ℝ)+1+(1+Λ)^a)^(1/a) := by
  obtain ⟨K,hK,hbound⟩ := bands_capacity a ha haν
  refine ⟨K,hK,fun n Λ hΛ => ?_⟩
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound n Λ hΛ)
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ K*((n : ℝ)+1+(1+Λ)^a)^(1/a))] at h
  exact h

/-- A uniform lower bound at every exponent strictly worse than the sharp
silver exponent. This is derived for actual arbitrary signed GD schedules;
it does not assert the still-open exact-exponent endpoint. -/
theorem almost_sharp_lower_bound (a : ℝ) (ha : 0 < a) (haν : a < Silver.nu) :
    ∃ c : ℝ, 0 < c ∧ ∀ h : List ℝ,
      ENNReal.ofReal (c*((h.length : ℝ)+1)^(-(1/a))) ≤ Problem.worstCase h := by
  obtain ⟨K,hK,hbound⟩ := capacity_real_bound a ha haν
  let D := K*((1 : ℝ)+3^a)^(1/a)
  have hD : 0 < D := mul_pos hK (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨1/D^2,by positivity,fun h => ?_⟩
  let n := h.length
  let steps : Fin n → ℝ := fun i => h[i.val]
  have hsteps : List.ofFn steps=h := List.ofFn_getElem
  let N := (n : ℝ)+1
  have hN : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hN0 : 0 < N := by linarith
  let z := N^(1/a)
  have hz : 1 ≤ z := Real.one_le_rpow hN (by positivity)
  have hz0 : 0 < z := by linarith
  have hza : z^a=N := by
    dsimp only [z]
    rw [← Real.rpow_mul hN0.le,show (1/a)*a=1 by field_simp,Real.rpow_one]
  let Λ := 2*z
  have hΛ : 2 ≤ Λ := by dsimp [Λ]; linarith
  have hbase : N+(1+Λ)^a ≤ (1+3^a)*N := by
    have hpow := Real.rpow_le_rpow (by dsimp [Λ]; linarith : 0 ≤ 1+Λ)
      (by dsimp [Λ]; linarith : 1+Λ ≤ 3*z) ha.le
    rw [Real.mul_rpow (by norm_num) hz0.le,hza] at hpow
    nlinarith
  have hcap := hbound n Λ (by linarith)
  have hscale := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by dsimp [N,Λ]; positivity : 0 ≤ N+(1+Λ)^a) hbase (by positivity : 0 ≤ 1/a)) hK.le
  rw [Real.mul_rpow (by positivity : 0 ≤ 1+(3 : ℝ)^a) hN0.le] at hscale
  have hcap' : capacityValue n Λ ≤ D*z := by
    change capacityValue n Λ ≤ K*(1+3^a)^(1/a)*N^(1/a)
    dsimp only [N] at hscale
    nlinarith
  have hcp := capacityValue_positive n Λ (by linarith)
  have hsq : (capacityValue n Λ)^2 ≤ (D*z)^2 := by nlinarith
  have hlower := capacity_worstCase_lower n steps Λ (by linarith)
  rw [hsteps] at hlower
  have hfrac := div_le_div_of_nonneg_left (by linarith : 0 ≤ Λ-1) (sq_pos_of_pos hcp) hsq
  have hquot : 1/(D^2*z) ≤ (Λ-1)/(D*z)^2 := by
    apply (div_le_div_iff₀ (by positivity : 0 < D^2*z) (sq_pos_of_pos (mul_pos hD hz0))).mpr
    dsimp only [Λ]
    have hz1 : z ≤ 2*z-1 := by linarith
    have hm := mul_le_mul_of_nonneg_left hz1 (by positivity : 0 ≤ D^2*z)
    nlinarith
  have hident : (1/D^2)*N^(-(1/a))=1/(D^2*z) := by
    rw [Real.rpow_neg hN0.le]
    dsimp only [z]
    ring
  have hreal := hquot.trans hfrac
  rw [← hident] at hreal
  exact (ENNReal.ofReal_le_ofReal hreal).trans hlower

end
end SilverAudit.Capacity
