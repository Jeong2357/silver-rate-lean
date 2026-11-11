-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ShadowIntegral

namespace SilverAudit.Bands
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 3000000

/-- Exact shadow charging: integrating the actual finite active-shadow sum
converts a pointwise gap budget into a weighted vertex-gain budget. -/
theorem shadow_charging (n : ℕ) (t g : Fin n → ℝ) (R : ℝ → ℝ)
    (ν a b l r ε A : ℝ) (hν : 0 < ν) (hab : a < b) (hlr : l ≤ r)
    (ht : ∀ i,t i ∈ Icc l r)
    (hR : IntervalIntegrable (fun y => Real.exp (ν*y)*R y) volume (l+a) (r+b))
    (hbudget : (∫ y in l+a..r+b,Real.exp (ν*y)*R y) ≤ A)
    (hpoint : ∀ y ∈ Icc (l+a) (r+b),
      (∑ i ∈ activeShadows n t a b y,g i) ≤ R y+ε*(activeShadows n t a b y).card) :
    (∑ i : Fin n,Real.exp (ν*t i)*g i) ≤
      A/shadowMass ν a b+ε*(∑ i : Fin n,Real.exp (ν*t i)) := by
  have hc := shadowMass_positive ν a b hν hab
  have hi := activeShadows_weighted_integrable n t g ν a b (l+a) (r+b)
  have hones := activeShadows_weighted_integrable n t (fun _ => 1) ν a b (l+a) (r+b)
  have hcomp :
      (∫ y in l+a..r+b,Real.exp (ν*y)*(∑ i ∈ activeShadows n t a b y,g i)) ≤
      ∫ y in l+a..r+b,(Real.exp (ν*y)*R y+
        ε*(Real.exp (ν*y)*(∑ i ∈ activeShadows n t a b y,(1 : ℝ)))) := by
    apply intervalIntegral.integral_mono_on (by linarith) hi (hR.add (hones.const_mul ε))
    intro y hy
    have hh := mul_le_mul_of_nonneg_left (hpoint y hy) (Real.exp_nonneg (ν*y))
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one,one_mul,mul_add,mul_assoc,mul_left_comm,mul_comm] using hh
  rw [integral_activeShadows_sum n t g ν a b l r hν.ne' hab.le ht,
    intervalIntegral.integral_add hR (hones.const_mul ε),intervalIntegral.integral_const_mul,
    integral_activeShadows_sum n t (fun _ => 1) ν a b l r hν.ne' hab.le ht] at hcomp
  simp only [mul_one] at hcomp
  have hcancel : (A/shadowMass ν a b)*shadowMass ν a b=A := div_mul_cancel₀ _ hc.ne'
  nlinarith

theorem shadow_charging_scaled (n : ℕ) (t g : Fin n → ℝ) (R : ℝ → ℝ)
    (ν a b l r F u W C : ℝ) (hν : 0 < ν) (hab : a < b) (hlr : l ≤ r)
    (hF : 0 ≤ F) (hu : 0 < u) (ht : ∀ i,t i ∈ Icc l r)
    (hR : IntervalIntegrable (fun y => Real.exp (ν*y)*R y) volume (l+a) (r+b))
    (hbudget : (∫ y in l+a..r+b,Real.exp (ν*y)*R y) ≤ C*W)
    (hweight : (∑ i : Fin n,Real.exp (ν*t i)) ≤ W*u)
    (hpoint : ∀ y ∈ Icc (l+a) (r+b),
      (∑ i ∈ activeShadows n t a b y,g i) ≤ R y+(F/u)*(activeShadows n t a b y).card) :
    (∑ i : Fin n,Real.exp (ν*t i)*g i) ≤ (C/shadowMass ν a b+F)*W := by
  have hb := shadow_charging n t g R ν a b l r (F/u) (C*W) hν hab hlr ht hR hbudget hpoint
  have hw := mul_le_mul_of_nonneg_left hweight (div_nonneg hF hu.le)
  have hid : (F/u)*(W*u)=F*W := by field_simp <;> ring
  rw [hid] at hw
  calc
    _ ≤ C*W/shadowMass ν a b+F*W := by linarith
    _ = (C/shadowMass ν a b+F)*W := by ring

end
end SilverAudit.Bands
