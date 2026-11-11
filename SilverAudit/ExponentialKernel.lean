-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.MonotoneAbel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace SilverAudit.Bands
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

def exponentialKernel (ν l t : ℝ) : ℝ := (1-Real.exp (ν*(l-t)))/ν

theorem exponentialKernel_nonneg (ν l t : ℝ) (hν : 0 < ν) (hlt : l ≤ t) :
    0 ≤ exponentialKernel ν l t := by
  have he : Real.exp (ν*(l-t)) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hν.le (sub_nonpos.mpr hlt))
  exact div_nonneg (sub_nonneg.mpr he) hν.le

theorem exponentialKernel_le (ν l t : ℝ) (hν : 0 < ν) :
    exponentialKernel ν l t ≤ 1/ν := by
  apply div_le_div_of_nonneg_right _ hν.le
  linarith [Real.exp_pos (ν*(l-t))]

theorem exponentialKernel_mono (ν l s t : ℝ) (hν : 0 < ν) (hst : s ≤ t) :
    exponentialKernel ν l s ≤ exponentialKernel ν l t := by
  have he : Real.exp (ν*(l-t)) ≤ Real.exp (ν*(l-s)) := Real.exp_le_exp.mpr (by nlinarith)
  apply div_le_div_of_nonneg_right _ hν.le
  linarith

theorem integral_exp_linear (ν l h : ℝ) (hν : ν ≠ 0) :
    (∫ y in l..h,Real.exp (ν*y))=(Real.exp (ν*h)-Real.exp (ν*l))/ν := by
  rw [intervalIntegral.integral_comp_mul_left Real.exp hν,integral_exp]
  ring

theorem integral_exp_kernel (ν l t : ℝ) (hν : ν ≠ 0) :
    (∫ y in l..t,Real.exp (ν*y))=Real.exp (ν*t)*exponentialKernel ν l t := by
  rw [integral_exp_linear ν l t hν]
  unfold exponentialKernel
  have hexp : Real.exp (ν*l)=Real.exp (ν*t)*Real.exp (ν*(l-t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

/-- The convolution kernel on an interval needs only the proved partial-sum
budget; its monotonicity gives a uniform bound independent of interval length. -/
theorem exponential_kernel_abel (c t : ℕ → ℝ) (m : ℕ) (ν l A : ℝ)
    (hν : 0 < ν) (hA : 0 ≤ A)
    (hprefix : ∀ j : ℕ,j ≤ m+1 → |∑ i ∈ Finset.range j,c i| ≤ A)
    (ht : ∀ j : ℕ,j ≤ m → l ≤ t j)
    (hmono : ∀ j : ℕ,j < m → t (j+1) ≤ t j) :
    |∑ j ∈ Finset.range (m+1),exponentialKernel ν l (t j)*c j| ≤ A/ν := by
  have hb := monotone_abel_bound c (fun j => exponentialKernel ν l (t j)) m A hprefix
    (fun j hj => exponentialKernel_nonneg ν l (t j) hν (ht j hj))
    (fun j hj => exponentialKernel_mono ν l (t (j+1)) (t j) hν (hmono j hj))
  calc
    _ ≤ A*exponentialKernel ν l (t 0) := hb
    _ ≤ A*(1/ν) := mul_le_mul_of_nonneg_left (exponentialKernel_le ν l (t 0) hν) hA
    _ = A/ν := by ring

end
end SilverAudit.Bands
