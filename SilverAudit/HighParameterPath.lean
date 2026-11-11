-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighEnvelope

namespace SilverAudit.HighNeighborhood
open HighParameters HighAffine HighVariation
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0

theorem split_fraction_positive (γ σ : ℝ) : 0 < ClockSplit.fraction γ σ := by
  unfold ClockSplit.fraction
  exact div_pos zero_lt_one (add_pos_of_pos_of_nonneg (Real.cosh_pos _) (Real.sqrt_nonneg _))

theorem split_fraction_equation (γ σ : ℝ) :
    2 * Real.cosh σ * ClockSplit.fraction γ σ +
      Real.exp γ * (ClockSplit.fraction γ σ)^2 = 1 := by
  have hp : 0 < Real.cosh σ + Real.sqrt ((Real.cosh σ)^2 + Real.exp γ) :=
    add_pos_of_pos_of_nonneg (Real.cosh_pos _) (Real.sqrt_nonneg _)
  have hs := Real.sq_sqrt (show 0 ≤ (Real.cosh σ)^2 + Real.exp γ by positivity)
  unfold ClockSplit.fraction
  field_simp
  nlinarith

theorem split_conservation (M : ℝ → ℝ) (γ σ t : ℝ) :
    ClockSplit.left M γ σ t + ClockSplit.right M γ σ t + ClockSplit.pivot M γ σ t = M t := by
  have h := split_fraction_equation (γ*t) (σ*t)
  rw [Real.cosh_eq] at h
  unfold ClockSplit.left ClockSplit.right ClockSplit.pivot
  rw [show -σ*t = -(σ*t) by ring]
  linear_combination M t * h

theorem massPath_left (a : Fin 16) (i : Fin 7) (t : ℝ) :
    massPath a (childL i) t =
      ClockSplit.left (massPath a (parentNode i)) (gamma a i).real (sigma a i).real t := by
  fin_cases i <;> rfl

theorem massPath_right (a : Fin 16) (i : Fin 7) (t : ℝ) :
    massPath a (childR i) t =
      ClockSplit.right (massPath a (parentNode i)) (gamma a i).real (sigma a i).real t := by
  fin_cases i <;> rfl

theorem massPath_conservation (a : Fin 16) (i : Fin 7) (t : ℝ) :
    massPath a (childL i) t + massPath a (childR i) t + HighVariation.pivotPath a i t =
      massPath a (parentNode i) t := by
  rw [massPath_left, massPath_right]
  exact split_conservation _ _ _ _

theorem massPath_positive (a : Fin 16) (i : Fin 15) (t : ℝ) : 0 < massPath a i t := by
  have hleft (M : ℝ → ℝ) (γ σ : ℝ) (hM : 0 < M t) : 0 < ClockSplit.left M γ σ t := by
    exact mul_pos (mul_pos hM (split_fraction_positive _ _)) (Real.exp_pos _)
  have hright (M : ℝ → ℝ) (γ σ : ℝ) (hM : 0 < M t) : 0 < ClockSplit.right M γ σ t := by
    exact mul_pos (mul_pos hM (split_fraction_positive _ _)) (Real.exp_pos _)
  have h0 : 0 < massPath0 a t := by
    unfold massPath0
    apply mul_pos _ (Real.exp_pos _)
    exact Q2.real_pos_of_lower_pos _ (by decide +kernel)
  have h1 := hleft _ (gamma a 0).real (sigma a 0).real h0
  have h2 := hright _ (gamma a 0).real (sigma a 0).real h0
  have h3 := hleft _ (gamma a 1).real (sigma a 1).real h1
  have h4 := hright _ (gamma a 1).real (sigma a 1).real h1
  have h5 := hleft _ (gamma a 2).real (sigma a 2).real h2
  have h6 := hright _ (gamma a 2).real (sigma a 2).real h2
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact hleft _ _ _ h3
  · exact hright _ _ _ h3
  · exact hleft _ _ _ h4
  · exact hright _ _ _ h4
  · exact hleft _ _ _ h5
  · exact hright _ _ _ h5
  · exact hleft _ _ _ h6
  · exact hright _ _ _ h6

theorem pivotPath_positive (a : Fin 16) (i : Fin 7) (t : ℝ) : 0 < HighVariation.pivotPath a i t := by
  exact mul_pos (mul_pos (massPath_positive _ _ _) (Real.exp_pos _))
    (sq_pos_of_pos (split_fraction_positive _ _))

/-- The actual log-mass/gain/asymmetry paths expressed in the sixteen
independent parameters of the affine continuation. -/
def parameterPath (a : Fin 16) (t : ℝ) : Param :=
  ![massPath a 4 t / HighVariation.pivotPath a 0 t,
    massPath a 3 t, massPath a 4 t, HighVariation.pivotPath a 1 t,
    massPath a 5 t, massPath a 6 t, HighVariation.pivotPath a 2 t,
    massPath a 7 t, HighVariation.pivotPath a 3 t,
    massPath a 9 t, HighVariation.pivotPath a 4 t,
    massPath a 11 t, HighVariation.pivotPath a 5 t,
    massPath a 13 t, HighVariation.pivotPath a 6 t,
    if a = 15 then t else 0]

theorem parameterPath_zero (a : Fin 16) : parameterPath a 0 = HighParameters.reference := by
  have hq : rq = Real.sqrt 2 - 1 := by simp [rq, High.q]
  funext i
  fin_cases i <;>
    simp [parameterPath, massPath_zero, pivotPath_zero, mass, HighVariation.pivot,
      HighParameters.reference, hq, Q2.real] <;> nlinarith [Q2.sqrt_two_sq]

theorem parameterPath_differentiableAt (a : Fin 16) : DifferentiableAt ℝ (parameterPath a) 0 := by
  apply differentiableAt_pi.mpr
  intro i
  have hm (j : Fin 15) := (massPath_hasDerivAt a j).differentiableAt
  have hp (j : Fin 7) := (pivotPath_hasDerivAt a j).differentiableAt
  have hb : HighVariation.pivotPath a 0 0 ≠ 0 := ne_of_gt (pivotPath_positive _ _ _)
  fin_cases i <;> dsimp [parameterPath]
  all_goals first | exact (hm 4).div (hp 0) hb | exact hm _ | exact hp _ | split_ifs <;> fun_prop

theorem gap_parameterPath (a : Fin 16) (t : ℝ) (i : Fin 8) :
    gap (parameterPath a t) i = massPath a (gapNode i) t := by
  have h3 := massPath_conservation a 3 t
  have h4 := massPath_conservation a 4 t
  have h5 := massPath_conservation a 5 t
  have h6 := massPath_conservation a 6 t
  change massPath a 7 t + massPath a 8 t + HighVariation.pivotPath a 3 t = massPath a 3 t at h3
  change massPath a 9 t + massPath a 10 t + HighVariation.pivotPath a 4 t = massPath a 4 t at h4
  change massPath a 11 t + massPath a 12 t + HighVariation.pivotPath a 5 t = massPath a 5 t at h5
  change massPath a 13 t + massPath a 14 t + HighVariation.pivotPath a 6 t = massPath a 6 t at h6
  fin_cases i <;> dsimp [gap, parameterPath, gapNode] <;> linarith

theorem pivot_parameterPath (a : Fin 16) (t : ℝ) (i : Fin 7) :
    HighParameters.pivot (parameterPath a t) i = HighVariation.pivotPath a (pivotOrder i) t := by
  have hm : massPath a 4 t ≠ 0 := ne_of_gt (massPath_positive _ _ _)
  fin_cases i <;> dsimp [HighParameters.pivot, parameterPath, pivotOrder]
  field_simp

theorem phase_parameterPath (a : Fin 16) (t : ℝ) (i : Fin 7) :
    phase (parameterPath a t) i = tauPath a i t := by
  simp only [phase, gap_parameterPath, pivot_parameterPath, tauPath]

theorem gradient_parameterPath (a : Fin 16) (t : ℝ) (i j : Fin 8) :
    gradient (parameterPath a t) i j = gradPath a i j t := by
  by_cases hi : i = 7
  · subst i
    rw [gradPath, if_pos rfl, High.grad_formula.2]
    change -(rq / massPath a 6 t) * (High.Y j).real = _
    simp only [High.vscale, Q2.real_mul, Q2.real_neg, rq]
    ring
  · simp only [gradient, gradPath, hi, ↓reduceIte]

theorem position_parameterPath (a : Fin 16) (t : ℝ) (i j : Fin 8) :
    position (parameterPath a t) i j = positionPath a i j t := by
  simp only [position, gap_parameterPath, gradient_parameterPath, phase_parameterPath]
  fin_cases i <;>
    simp [Fin.sum_univ_succ, positionPath, positionPath0, positionPath1, positionPath2,
      positionPath3, positionPath4, positionPath5, positionPath6, positionPath7, gapNode] <;> ring

theorem endpoint_parameterPath (a : Fin 16) (t : ℝ) (i j : Fin 8) :
    endpoint (parameterPath a t) i 1 j = endpointPath a i j t := by
  simp only [endpoint, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
    position_parameterPath, gap_parameterPath, gradient_parameterPath, endpointPath]
  norm_num [Q2.real]
  ring

theorem target_parameterPath (a : Fin 16) (t : ℝ) :
    target (parameterPath a t) = targetPath a t := by
  have h1 := massPath_conservation a 1 t
  have h2 := massPath_conservation a 2 t
  change massPath a 3 t + massPath a 4 t + HighVariation.pivotPath a 1 t = massPath a 1 t at h1
  change massPath a 5 t + massPath a 6 t + HighVariation.pivotPath a 2 t = massPath a 2 t at h2
  change rq^2 * (massPath a 4 t / HighVariation.pivotPath a 0 t)^2 *
    (massPath a 3 t * (massPath a 3 t + massPath a 4 t + HighVariation.pivotPath a 1 t) /
      (HighVariation.pivotPath a 1 t * massPath a 4 t)) *
    (massPath a 5 t * (massPath a 5 t + massPath a 6 t + HighVariation.pivotPath a 2 t) /
      (HighVariation.pivotPath a 2 t * massPath a 6 t)) = _
  rw [h1, h2]
  simp only [targetPath, Q2.real_mul, rq, pow_two]

end
end SilverAudit.HighNeighborhood
