-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighParameters

namespace SilverAudit.HighParameters
open Matrix SilverAudit.HighAffine
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0

def columnInjection : Matrix (Fin 43) (Fin 25) ℝ := fun k j => if k = columns j then 1 else 0

theorem mul_columnInjection (A : Matrix (Fin 25) (Fin 43) ℝ) :
    A * columnInjection = A.submatrix id columns := by
  ext i j
  simp [Matrix.mul_apply, columnInjection]

/-- Fix the eighteen unselected coordinates and solve the selected twenty-five. -/
def solution (seed : Fin 43 → ℝ) (θ : Param) : Fin 43 → ℝ :=
  seed + columnInjection *ᵥ ((minor θ)⁻¹ *ᵥ (rhs - coefficients θ *ᵥ seed))

theorem solution_satisfies (seed : Fin 43 → ℝ) (θ : Param) (hdet : (minor θ).det ≠ 0) :
    coefficients θ *ᵥ solution seed θ = rhs := by
  unfold solution
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, mul_columnInjection]
  change coefficients θ *ᵥ seed + minor θ *ᵥ ((minor θ)⁻¹ *ᵥ (rhs - coefficients θ *ᵥ seed)) = rhs
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  abel

theorem solution_reference (seed : Fin 43 → ℝ) (hseed : realA *ᵥ seed = rhs) :
    solution seed reference = seed := by
  simp [solution, coefficients_reference, hseed]

theorem solution_fixed_coordinates (seed : Fin 43 → ℝ) (θ : Param) (k : Fin 43)
    (hk : ∀ j, k ≠ columns j) : solution seed θ k = seed k := by
  simp only [solution, Pi.add_apply, Matrix.mulVec, dotProduct, columnInjection,
    hk, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]

theorem analytic_solution (seed : Fin 43 → ℝ) (θ : Param)
    (h0 : θ 0 ≠ 0) (h5 : θ 5 ≠ 0) (hdet : (minor θ).det ≠ 0) (k : Fin 43) :
    AnalyticAt ℝ (fun t => solution seed t k) θ := by
  have hc := analytic_coefficients θ h0 h5
  have hi := AnalyticMatrix.inverse (analytic_minor θ h0 h5) hdet
  simp only [solution, Pi.add_apply, Matrix.mulVec, dotProduct, Pi.sub_apply]
  fun_prop

theorem analytic_solution_reference (seed : Fin 43 → ℝ) (k : Fin 43) :
    AnalyticAt ℝ (fun θ => solution seed θ k) reference :=
  analytic_solution seed reference (by change (1 : ℝ) ≠ 0; norm_num)
    (by change (1 : ℝ) ≠ 0; norm_num) minor_reference_det k

theorem continuous_solution_reference (seed : Fin 43 → ℝ) : ContinuousAt (solution seed) reference := by
  apply continuousAt_pi.mpr
  intro k
  exact (analytic_solution_reference seed k).continuousAt

theorem eventually_solution_satisfies (seed : Fin 43 → ℝ) :
    ∀ᶠ θ in nhds reference, coefficients θ *ᵥ solution seed θ = rhs := by
  filter_upwards [eventually_minor_invertible] with θ hθ
  exact solution_satisfies seed θ hθ

end
end SilverAudit.HighParameters
