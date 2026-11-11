-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.JumpIntegral

namespace SilverAudit.Bands
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2200000

/-- Integral control derived from finite gain budgets and the actual lower
floor. No integral estimate or cancellation premise is assumed. -/
theorem integrated_jump_budget (g t : ℕ → ℝ) (n : ℕ) (ν z l h A Z N : ℝ)
    (hν : 0 < ν) (hlh : l ≤ h) (hA : 0 ≤ A) (hZ : 0 ≤ Z) (hN : 0 ≤ N)
    (ht : ∀ i<n,t i ∈ Icc l h)
    (hmono : ∀ i : ℕ,i+1<n → t (i+1) ≤ t i)
    (hprefix : ∀ j : ℕ,j ≤ n → |∑ i ∈ Finset.range j,Real.exp (ν*t i)*g i| ≤ A)
    (hboundary : Real.exp (ν*h)*z ≤ Z)
    (hfloor : ∀ᵐ y ∂volume,y ∈ Icc l h → -N ≤ Real.exp (ν*y)*jumpLog g t n z y) :
    (∫ y in l..h,Real.exp (ν*y)*max (jumpLog g t n z y) 0) ≤
      (Z+A)/ν+N*(h-l) := by
  have hkernel : |∑ i ∈ Finset.range n,exponentialKernel ν l (t i)*(Real.exp (ν*t i)*g i)| ≤ A/ν := by
    cases n with
    | zero => simpa only [Finset.range_zero,Finset.sum_empty,abs_zero] using div_nonneg hA hν.le
    | succ m =>
      exact exponential_kernel_abel (fun i => Real.exp (ν*t i)*g i) t m ν l A hν hA hprefix
        (fun i hi => (ht i (by omega)).1) (fun i hi => hmono i (by omega))
  have hdiff : 0 ≤ Real.exp (ν*h)-Real.exp (ν*l) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlh hν.le))
  have hb : z*(Real.exp (ν*h)-Real.exp (ν*l))/ν ≤ Z/ν := by
    apply div_le_div_of_nonneg_right _ hν.le
    by_cases hz : 0 ≤ z
    · have hsmall := mul_le_mul_of_nonneg_left (show Real.exp (ν*h)-Real.exp (ν*l) ≤ Real.exp (ν*h) by
        linarith [Real.exp_pos (ν*l)]) hz
      nlinarith
    · have hneg := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hz) hdiff
      exact hneg.trans hZ
  have hsigned : (∫ y in l..h,Real.exp (ν*y)*jumpLog g t n z y) ≤ (Z+A)/ν := by
    rw [integral_jumpLog_identity g t n ν z l h hν.ne' ht]
    have hlow := (abs_le.mp hkernel).1
    calc
      _ ≤ Z/ν+A/ν := by linarith
      _ = (Z+A)/ν := by ring
  have hi := weighted_jumpLog_integrable g t n ν z l h
  have hip := weighted_jumpLog_positive_integrable g t n ν z l h
  have hcompare : (∫ y in l..h,Real.exp (ν*y)*max (jumpLog g t n z y) 0) ≤
      ∫ y in l..h,(Real.exp (ν*y)*jumpLog g t n z y+N) := by
    apply intervalIntegral.integral_mono_ae_restrict hlh hip (hi.add intervalIntegrable_const)
    change ∀ᵐ y ∂volume.restrict (Icc l h),
      Real.exp (ν*y)*max (jumpLog g t n z y) 0 ≤ Real.exp (ν*y)*jumpLog g t n z y+N
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hfloor] with y hy
    intro hymem
    have hf := hy hymem
    by_cases hz : 0 ≤ jumpLog g t n z y
    · rw [max_eq_left hz]
      linarith
    · rw [max_eq_right (le_of_not_ge hz),mul_zero]
      linarith
  rw [intervalIntegral.integral_add hi intervalIntegrable_const,intervalIntegral.integral_const] at hcompare
  have hc : (h-l) • N=N*(h-l) := by simp only [smul_eq_mul]; ring
  rw [hc] at hcompare
  linarith

/-- The band-width scaling cancels the reciprocal-scale logarithmic floor. -/
theorem integrated_jump_scaled (g t : ℕ → ℝ) (n : ℕ) (ν z l h C W u M : ℝ)
    (hν : 0 < ν) (hlh : l ≤ h) (hC : 0 ≤ C) (hW : 0 ≤ W) (hu : 0 < u)
    (hwidth : h-l ≤ M*u)
    (ht : ∀ i<n,t i ∈ Icc l h)
    (hmono : ∀ i : ℕ,i+1<n → t (i+1) ≤ t i)
    (hprefix : ∀ j : ℕ,j ≤ n → |∑ i ∈ Finset.range j,Real.exp (ν*t i)*g i| ≤ C*W)
    (hboundary : Real.exp (ν*h)*z ≤ C*W)
    (hfloor : ∀ᵐ y ∂volume,y ∈ Icc l h → -(C*W/u) ≤ Real.exp (ν*y)*jumpLog g t n z y) :
    (∫ y in l..h,Real.exp (ν*y)*max (jumpLog g t n z y) 0) ≤ (2*C/ν+C*M)*W := by
  have hCW := mul_nonneg hC hW
  have hb := integrated_jump_budget g t n ν z l h (C*W) (C*W) (C*W/u)
    hν hlh hCW hCW (div_nonneg hCW hu.le) ht hmono hprefix hboundary hfloor
  have hw := mul_le_mul_of_nonneg_left hwidth (div_nonneg hCW hu.le)
  have hid : C*W/u*(M*u)=C*M*W := by field_simp <;> ring
  rw [hid] at hw
  calc
    _ ≤ (C*W+C*W)/ν+C*M*W := by linarith
    _ = (2*C/ν+C*M)*W := by ring

end
end SilverAudit.Bands
