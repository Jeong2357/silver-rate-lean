-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighClockMap
import SilverAudit.SmoothIncrement

namespace SilverAudit.HighClockMap
open HighParameters HighAffine HighVariation HighNeighborhood Matrix
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 0

theorem sourceNorm_expansion (θ : Param) (ξ : Coordinates) :
    sourceNorm θ ξ=∑ k, objectiveCoeff θ k*ξ k :=
  (lifted_bilinear_action _ _ _).symm

theorem sourceNorm_solution_analytic (seed : Coordinates) :
    AnalyticAt ℝ (fun θ => sourceNorm θ (solution seed θ)) HighParameters.reference := by
  have ho (k : Fin 43) := analytic_objectiveCoeff HighParameters.reference
    (by change (1 : ℝ) ≠ 0; norm_num) (by change (1 : ℝ) ≠ 0; norm_num) k
  have hs (k : Fin 43) := analytic_solution_reference seed k
  simp only [sourceNorm_expansion]
  fun_prop

theorem logScore_contDiffAt (seed : Coordinates) (hseed : realA *ᵥ seed=rhs) :
    ContDiffAt ℝ 1 (logScore seed) HighParameters.reference := by
  have hn : sourceNorm HighParameters.reference (solution seed HighParameters.reference) ≠ 0 := by
    rw [solution_reference seed hseed,sourceNorm_reference seed hseed]
    exact ne_of_gt D_positive
  have ht : target HighParameters.reference ≠ 0 := by rw [target_reference]; exact ne_of_gt D_positive
  exact (analytic_target_reference.contDiffAt.div
    (sourceNorm_solution_analytic seed).contDiffAt hn).log (div_ne_zero ht hn)

def score (seed : Coordinates) (c : Coord) : ℝ := logScore seed (parameters c)

theorem score_contDiffAt (seed : Coordinates) (hseed : realA *ᵥ seed=rhs) :
    ContDiffAt ℝ 1 (score seed) 0 := by
  have h := logScore_contDiffAt seed hseed
  rw [← parameters_zero] at h
  exact h.comp 0 (parameters_contDiff.contDiffAt.of_le (by simp))

theorem axis_zero (a : Fin 16) : axis a 0=0 := by ext i; simp [axis]

theorem axis_smul (a : Fin 16) (t : ℝ) : axis a t=t • axis a 1 := by
  ext i
  simp [axis,Pi.smul_apply,smul_eq_mul]

theorem axis_hasDerivAt (a : Fin 16) : HasDerivAt (axis a) (axis a 1) 0 := by
  have h := (hasDerivAt_id (0 : ℝ)).smul_const (axis a 1)
  simpa only [one_smul,← axis_smul,id_eq] using h

theorem score_axis_derivative (κ : ℝ) (σ : Sign) (i : Fin 7) :
    (fderiv ℝ (score (signSeed κ σ)) 0) (axis (gammaRow i) 1) =
      ((publishedVariation (gammaRow i)).real+κ*signValue σ i)/D.real := by
  have hd := (score_contDiffAt (signSeed κ σ) (perturb_feasible _)).differentiableAt (by norm_num)
  have hax : HasFDerivAt (score (signSeed κ σ)) (fderiv ℝ (score (signSeed κ σ)) 0)
      (axis (gammaRow i) 0) := by simpa only [axis_zero] using hd.hasFDerivAt
  have h := hax.comp_hasDerivAt 0 (axis_hasDerivAt (gammaRow i))
  have he : (score (signSeed κ σ) ∘ axis (gammaRow i)) =
      (fun t => logScore (signSeed κ σ) (parameterPath (gammaRow i) t)) := by
    ext t
    simp [score,parameters_axis]
  rw [he] at h
  exact h.unique (sign_logScore_derivative κ σ i)

theorem score_uniform_increment (κ : ℝ) (σ : Sign) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : Coord, ‖x‖ < δ → ‖y‖ < δ →
      |score (signSeed κ σ) y-score (signSeed κ σ) x-
        (fderiv ℝ (score (signSeed κ σ)) 0) (y-x)| ≤ ε*‖y-x‖ :=
  SmoothIncrement.uniform_increment (score_contDiffAt _ (perturb_feasible _)) hε

end
end SilverAudit.HighClockMap
