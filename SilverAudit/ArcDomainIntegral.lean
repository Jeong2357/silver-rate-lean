-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ArcGeometry

namespace SilverAudit.Arc
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 800000

def reciprocalPrimitive (k : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in 0..t, 1/k s
def domainIntegral (k r : ℝ → ℝ) (Θ t : ℝ) : ℝ :=
  Real.exp (-reciprocalPrimitive k t)*
    ∫ s in t..Θ, r s*Real.exp (reciprocalPrimitive k s)

theorem reciprocalPrimitive_derivative (k : ℝ → ℝ) (hk : Continuous k)
    (hpos : ∀ t, 0 < k t) (t : ℝ) :
    HasDerivAt (reciprocalPrimitive k) (1/k t) t := by
  have hc : Continuous (fun t => 1/k t) := continuous_const.div hk (fun t => (hpos t).ne')
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem reciprocalPrimitive_continuous (k : ℝ → ℝ) (hk : Continuous k)
    (hpos : ∀ t, 0 < k t) : Continuous (reciprocalPrimitive k) :=
  continuous_iff_continuousAt.mpr (fun t => (reciprocalPrimitive_derivative k hk hpos t).continuousAt)

theorem domainIntegral_derivative (k r : ℝ → ℝ) (hk : Continuous k) (hr : Continuous r)
    (hpos : ∀ t, 0 < k t) (Θ t : ℝ) :
    HasDerivAt (domainIntegral k r Θ) (-r t-domainIntegral k r Θ t/k t) t := by
  have hA := reciprocalPrimitive_derivative k hk hpos t
  have hc := hr.mul (Real.continuous_exp.comp (reciprocalPrimitive_continuous k hk hpos))
  have hB := intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable t Θ)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have h := hA.neg.exp.mul hB
  convert! h using 1
  dsimp [domainIntegral]
  have he : Real.exp (-reciprocalPrimitive k t)*Real.exp (reciprocalPrimitive k t)=1 := by
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  linear_combination r t*he

theorem domainIntegral_terminal (k r : ℝ → ℝ) (Θ : ℝ) : domainIntegral k r Θ Θ=0 := by
  simp [domainIntegral]

theorem domainIntegral_nonnegative (k r : ℝ → ℝ) (Θ t : ℝ) (ht : t ≤ Θ)
    (hr : ∀ s ∈ Icc t Θ, 0 ≤ r s) : 0 ≤ domainIntegral k r Θ t := by
  apply mul_nonneg (Real.exp_pos _).le
  exact intervalIntegral.integral_nonneg ht (fun s hs => mul_nonneg (hr s hs) (Real.exp_pos _).le)

theorem domainIntegral_positive (k r : ℝ → ℝ) (hk : Continuous k) (hr : Continuous r)
    (hpos : ∀ t, 0 < k t) (Θ t : ℝ) (ht : t < Θ)
    (hrpos : ∀ s ∈ Icc t Θ, 0 < r s) : 0 < domainIntegral k r Θ t := by
  apply mul_pos (Real.exp_pos _)
  have hc := hr.mul (Real.continuous_exp.comp (reciprocalPrimitive_continuous k hk hpos))
  exact intervalIntegral.integral_pos ht hc.continuousOn
    (fun s hs => (mul_pos (hrpos s ⟨hs.1.le,hs.2⟩) (Real.exp_pos _)).le)
    ⟨t,⟨le_rfl,ht.le⟩,mul_pos (hrpos t ⟨le_rfl,ht.le⟩) (Real.exp_pos _)⟩

theorem reciprocalPrimitive_monotone (k : ℝ → ℝ) (hk : Continuous k)
    (hpos : ∀ t, 0 < k t) : Monotone (reciprocalPrimitive k) := by
  apply monotone_of_deriv_nonneg (fun t => (reciprocalPrimitive_derivative k hk hpos t).differentiableAt)
  intro t
  rw [(reciprocalPrimitive_derivative k hk hpos t).deriv]
  exact (one_div_pos.mpr (hpos t)).le

theorem domainIntegral_size (k r : ℝ → ℝ) (hk : Continuous k) (hr : Continuous r)
    (hpos : ∀ t, 0 < k t) (Θ c : ℝ) (hΘ : 0 ≤ Θ)
    (hrange : ∀ t ∈ Icc 0 Θ, 0 ≤ r t ∧ r t ≤ c) :
    domainIntegral k r Θ 0 ≤ c*Θ*Real.exp (∫ s in 0..Θ, 1/k s) := by
  have hc := hr.mul (Real.continuous_exp.comp (reciprocalPrimitive_continuous k hk hpos))
  have hbound : ∀ t ∈ Icc 0 Θ, r t*Real.exp (reciprocalPrimitive k t) ≤
      c*Real.exp (reciprocalPrimitive k Θ) := by
    intro t ht
    have hm := (Real.exp_le_exp.mpr (reciprocalPrimitive_monotone k hk hpos ht.2))
    exact (mul_le_mul_of_nonneg_left hm (hrange t ht).1).trans
      (mul_le_mul_of_nonneg_right (hrange t ht).2 (Real.exp_pos _).le)
  have h := intervalIntegral.integral_mono_on (μ := volume) hΘ (hc.intervalIntegrable 0 Θ)
    (intervalIntegrable_const) hbound
  simp only [domainIntegral,reciprocalPrimitive,intervalIntegral.integral_same,neg_zero,
    Real.exp_zero,one_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at *
  change (∫ s in 0..Θ, r s*Real.exp (∫ v in 0..s, 1/k v)) ≤
    Θ*(c*Real.exp (∫ v in 0..Θ, 1/k v)) at h
  nlinarith

end
end SilverAudit.Arc
