-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighParameterPath

namespace SilverAudit.HighNeighborhood
open HighParameters HighAffine HighVariation Matrix
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0

theorem lagrangian_expanded (θ : Param) (ξ : Coordinates) :
    lagrangian θ ξ =
      (∑ r : Fin 16, (weights ⟨7+r.val, by omega⟩).real *
        inner ξ (fun j => gradient θ (pair r).1 j - gradient θ (pair r).2 j)
          (endpoint θ (pair r).1 1)) +
      fixedTerm ξ - sourceNorm θ ξ + target θ := by
  rw [lagrangian_formula, Fin.sum_univ_add (a := 7) (b := 16)]
  change
    ((∑ i : Fin 7, (weights ⟨i.val, by omega⟩).real * (coefficients θ *ᵥ ξ) ⟨i.val, by omega⟩) +
      ∑ r : Fin 16, (weights ⟨7+r.val, by omega⟩).real * (coefficients θ *ᵥ ξ) ⟨7+r.val, by omega⟩) +
      D.real * ((coefficients θ *ᵥ ξ) 23 - 1) - sourceNorm θ ξ + target θ = _
  simp only [coefficient_offset_row, coefficient_active_row, coefficient_unit_row,
    inner_sub_left, plane, fixedTerm]
  have hy : inner ξ Y Y = dotOf High.Y High.Y ξ := rfl
  rw [hy]
  simp only [mul_sub, mul_add, mul_neg, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

theorem lagrangian_parameterPath (a : Fin 16) (t : ℝ) (ξ : Coordinates) :
    lagrangian (parameterPath a t) ξ = lagrangianPath a ξ t := by
  rw [lagrangian_expanded, target_parameterPath]
  simp only [sourceNorm, inner, gradient_parameterPath, endpoint_parameterPath,
    position_parameterPath, lagrangianPath, dotPath, gradientDifference]

/-- The table of sixteen derivatives applies to the moving analytic Gram solution,
not just to a Gram matrix held fixed while differentiating. -/
theorem moving_objective_derivative (a : Fin 16) (seed : Coordinates)
    (hseed : realA *ᵥ seed = rhs) :
    HasDerivAt (fun t => targetPath a t -
      sourceNorm (parameterPath a t) (solution seed (parameterPath a t)))
      (linearAction a seed + (constant a).real) 0 := by
  have h := solution_objective_hasDerivAt (parameterPath_differentiableAt a)
    (parameterPath_zero a) seed hseed
  have hf : (fun t => lagrangian (parameterPath a t) seed) = lagrangianPath a seed :=
    funext (fun t => lagrangian_parameterPath a t seed)
  simpa only [target_parameterPath, hf, (lagrangianPath_hasDerivAt a seed).deriv] using h

theorem moving_logScore_derivative (a : Fin 16) (seed : Coordinates)
    (hseed : realA *ᵥ seed = rhs) :
    HasDerivAt (fun t => logScore seed (parameterPath a t))
      ((linearAction a seed + (constant a).real) / D.real) 0 := by
  have h := solution_logScore_hasDerivAt (parameterPath_differentiableAt a)
    (parameterPath_zero a) seed hseed
  have hf : (fun t => lagrangian (parameterPath a t) seed) = lagrangianPath a seed :=
    funext (fun t => lagrangian_parameterPath a t seed)
  simpa only [hf, (lagrangianPath_hasDerivAt a seed).deriv] using h

theorem reference_logScore_derivative (a : Fin 16) :
    HasDerivAt (fun t => logScore HighNeighborhood.reference (parameterPath a t))
      ((publishedVariation a).real / D.real) 0 := by
  have h := moving_logScore_derivative a HighNeighborhood.reference reference_affine_feasible
  have hr : linearAction a HighNeighborhood.reference + (constant a).real = (publishedVariation a).real :=
    real_reference_variation a
  rwa [hr] at h

theorem sign_logScore_derivative (κ : ℝ) (σ : Sign) (i : Fin 7) :
    HasDerivAt (fun t => logScore (signSeed κ σ) (parameterPath (gammaRow i) t))
      (((publishedVariation (gammaRow i)).real + κ * signValue σ i) / D.real) 0 := by
  have h := moving_logScore_derivative (gammaRow i) (signSeed κ σ) (perturb_feasible _)
  have hd := perturb_derivative (fun j => κ * signValue σ j) i
  have he := (lagrangianPath_hasDerivAt (gammaRow i) (signSeed κ σ)).unique hd
  rwa [he] at h

/-- Common finite feasibility for all sign branches, together with the actual
log-score derivatives of their moving analytic Gram solutions. -/
theorem uniform_box_scored_family : ∃ κ > 0, ∃ δ > 0, ∀ σ : Sign,
    (∀ i : Fin 7, HasDerivAt
      (fun t => logScore (signSeed κ σ) (parameterPath (gammaRow i) t))
      (((publishedVariation (gammaRow i)).real + κ * signValue σ i) / D.real) 0) ∧
    (∀ θ, (∀ a, |θ a-HighParameters.reference a| ≤ δ) →
      ParametersPositive θ ∧ FiniteConditions θ (solution (signSeed κ σ) θ) ∧
      0 < sourceNorm θ (solution (signSeed κ σ) θ) ∧
      ∀ k, AnalyticAt ℝ (fun t => solution (signSeed κ σ) t k) θ) := by
  obtain ⟨κ,hκ,δ,hδ,hfam⟩ := uniform_box_finite_family
  exact ⟨κ,hκ,δ,hδ,fun σ => ⟨sign_logScore_derivative κ σ,(hfam σ).2⟩⟩

end
end SilverAudit.HighNeighborhood
