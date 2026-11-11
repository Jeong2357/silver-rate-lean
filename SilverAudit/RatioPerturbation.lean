-- SPDX-License-Identifier: GPL-3.0-only
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace SilverAudit.Calculus
noncomputable section
set_option maxHeartbeats 800000

theorem ratio_perturbation (u v u₀ v₀ α β η : ℝ) (hu₀ : 0 < u₀) (hv₀ : 0 < v₀)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hη : 0 ≤ η) (hv : v₀/2 ≤ v)
    (hu : |u-u₀| ≤ α*η) (hvclose : |v-v₀| ≤ β*η) :
    |u/v-u₀/v₀| ≤ (2*(α*v₀+u₀*β)/v₀^2)*η := by
  have hvpos : 0 < v := lt_of_lt_of_le (by linarith) hv
  have hnum : |u*v₀-u₀*v| ≤ (α*v₀+u₀*β)*η := by
    have he : u*v₀-u₀*v=v₀*(u-u₀)+-(u₀*(v-v₀)) := by ring
    rw [he]
    have h := abs_add_le (v₀*(u-u₀)) (-(u₀*(v-v₀)))
    rw [abs_neg,abs_mul,abs_mul,abs_of_pos hv₀,abs_of_pos hu₀] at h
    nlinarith [mul_le_mul_of_nonneg_left hu hv₀.le,mul_le_mul_of_nonneg_left hvclose hu₀.le]
  have he : u/v-u₀/v₀=(u*v₀-u₀*v)/(v*v₀) := by field_simp <;> ring
  rw [he,abs_div,abs_of_pos (mul_pos hvpos hv₀)]
  calc
    _ ≤ ((α*v₀+u₀*β)*η)/(v*v₀) := div_le_div_of_nonneg_right hnum (mul_pos hvpos hv₀).le
    _ ≤ ((α*v₀+u₀*β)*η)/(v₀^2/2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hv hv₀.le]
    _ = _ := by field_simp <;> ring

end
end SilverAudit.Calculus
