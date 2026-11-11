-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.MassDeficit

namespace SilverAudit.Bands
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2400000

theorem weighted_effectiveMassDeficit_integrable (n : ℕ) (h : Fin n → ℝ) (B Λ l r : ℝ)
    (hB : 0 < B) (hΛ : 0 ≤ Λ) :
    IntervalIntegrable (fun y => Real.exp (Silver.nu*y)*effectiveMassDeficit n h B Λ y) volume l r := by
  have hs := weighted_effectiveLogShift_integrable n h B Λ l r
  have hp := weighted_effectiveLogShift_integrable n (fun i => max (h i) 0) B Λ l r
  apply (hp.sub hs).congr
  intro y hy
  dsimp only
  rw [effectiveMassDeficit_difference n h B Λ y hB hΛ]
  ring

/-- The literal logarithmic mass-deficit integral follows from the proved
positive-mass integral bound and the signed pointwise floor. -/
theorem negative_mass_finite (n : ℕ) (h : Fin n → ℝ) (B Λ l r u W C K M : ℝ)
    (hB : 0 < B) (hΛ : 0 ≤ Λ) (hlr : l ≤ r) (hu : 0 < u)
    (hC : 0 ≤ C) (hW : 0 ≤ W) (hwidth : r-l ≤ M*u)
    (hpositive : (∫ y in l..r,Real.exp (Silver.nu*y)*max
      (effectiveRankLog n (fun i => max (h i) 0) B Λ y-Real.log Λ) 0) ≤ K*W)
    (hfloor : ∀ y ∈ Icc l r,-(C*W/u) ≤ Real.exp (Silver.nu*y)*(effectiveRankLog n h B Λ y-Real.log Λ)) :
    (∫ y in l..r,Real.exp (Silver.nu*y)*effectiveMassDeficit n h B Λ y) ≤ (K+C*M)*W := by
  have hCW := mul_nonneg hC hW
  have hconst : IntervalIntegrable (fun _ : ℝ => C*W/u) volume l r := intervalIntegrable_const
  have hpi := weighted_effectiveLogPositive_integrable n (fun i => max (h i) 0) B Λ l r
  have hbound : (∫ y in l..r,Real.exp (Silver.nu*y)*effectiveMassDeficit n h B Λ y) ≤
      ∫ y in l..r,(Real.exp (Silver.nu*y)*max
        (effectiveRankLog n (fun i => max (h i) 0) B Λ y-Real.log Λ) 0+C*W/u) := by
    apply intervalIntegral.integral_mono_on hlr
      (weighted_effectiveMassDeficit_integrable n h B Λ l r hB hΛ) (hpi.add hconst)
    intro y hy
    have hf := hfloor y hy
    have hp := mul_le_mul_of_nonneg_left
      (le_max_left (effectiveRankLog n (fun i => max (h i) 0) B Λ y-Real.log Λ) 0) (Real.exp_nonneg (Silver.nu*y))
    rw [effectiveMassDeficit_difference n h B Λ y hB hΛ]
    nlinarith
  rw [intervalIntegral.integral_add hpi hconst,intervalIntegral.integral_const] at hbound
  have hw := mul_le_mul_of_nonneg_left hwidth (div_nonneg hCW hu.le)
  have hid : C*W/u*(M*u)=C*M*W := by field_simp <;> ring
  rw [hid] at hw
  simp only [smul_eq_mul] at hbound
  nlinarith

end
end SilverAudit.Bands
