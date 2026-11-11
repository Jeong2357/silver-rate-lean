-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighFiniteBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace SilverAudit.HighNeighborhood
open HighParameters HighAffine Matrix
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0

def objectiveCoeff (θ : Param) (k : Fin 43) : ℝ :=
  if h : k.val < 36 then
    HighParameters.bilinearCoeff (position θ 0) (position θ 0) ⟨k.val,h⟩ else 0

def dualCoeff (θ : Param) (k : Fin 43) : ℝ :=
  (∑ i : Fin 23, (weights i).real * coefficients θ i.castSucc.castSucc k) +
    D.real * coefficients θ 23 k - objectiveCoeff θ k

/-- The target squared source norm q² a₁² D₁ D₂ in the paper. -/
def target (θ : Param) : ℝ :=
  rq^2 * θ 0^2 *
    (θ 1 * (θ 1 + θ 2 + θ 3) / (θ 3 * θ 2)) *
    (θ 4 * (θ 4 + θ 5 + θ 6) / (θ 6 * θ 5))

def sourceNorm (θ : Param) (ξ : Coordinates) : ℝ :=
  inner ξ (position θ 0) (position θ 0)

def lagrangian (θ : Param) (ξ : Coordinates) : ℝ :=
  (∑ k, dualCoeff θ k * ξ k) + target θ - D.real

theorem objectiveCoeff_reference (k : Fin 43) :
    objectiveCoeff HighParameters.reference k = (objective k).real := by
  simp only [objectiveCoeff, objective, position_reference_vector,
    bilinearCoeff_real, apply_dite Q2.real, Q2.real_zero]

theorem dualCoeff_reference (k : Fin 43) : dualCoeff HighParameters.reference k = 0 := by
  simp only [dualCoeff, coefficients_reference, objectiveCoeff_reference,
    real_dual_coefficients, sub_self]

theorem target_reference : target HighParameters.reference = D.real := by
  have hq : rq ≠ 0 := ne_of_gt (by simpa only [rq, HighVariation.real_q] using ClockSplit.q_positive)
  have hq2 := rq_equation
  have hd : D.real = 3 + 2 * Real.sqrt 2 := by norm_num [D]; nlinarith [Q2.sqrt_two_sq]
  have hs : Real.sqrt 2 = rq + 1 := by simp [rq, High.q]
  change rq^2 * 1^2 * (1 * (1+1+rq)/(rq*1)) * (1 * (1+1+rq)/(rq*1)) = D.real
  rw [hd, hs]
  field_simp
  nlinarith [sq_nonneg (rq - 1)]

theorem D_positive : 0 < D.real := by
  exact Q2.real_pos_of_lower_pos _ (by decide +kernel)

theorem lagrangian_reference (ξ : Coordinates) : lagrangian HighParameters.reference ξ = 0 := by
  simp [lagrangian, dualCoeff_reference, target_reference]

theorem lagrangian_formula (θ : Param) (ξ : Coordinates) :
    lagrangian θ ξ =
      (∑ i : Fin 23, (weights i).real * (coefficients θ *ᵥ ξ) i.castSucc.castSucc) +
      D.real * ((coefficients θ *ᵥ ξ) 23 - 1) - sourceNorm θ ξ + target θ := by
  simp only [lagrangian, dualCoeff, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  have ho : (∑ k, objectiveCoeff θ k * ξ k) = sourceNorm θ ξ :=
    lifted_bilinear_action _ _ _
  rw [ho]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
  rw [Finset.sum_comm (f := fun k i => (weights i).real * coefficients θ i.castSucc.castSucc k * ξ k)]
  simp only [mul_sub, Finset.mul_sum, ← mul_assoc]
  ring

theorem lagrangian_feasible (θ : Param) (ξ : Coordinates)
    (h : coefficients θ *ᵥ ξ = rhs) :
    lagrangian θ ξ = target θ - sourceNorm θ ξ := by
  rw [lagrangian_formula, h]
  have hz (i : Fin 23) : rhs i.castSucc.castSucc = 0 := by
    simp [rhs, show i.castSucc.castSucc ≠ (23 : Fin 25) by
      intro he; have := congrArg Fin.val he; simp at this; omega]
  simp only [hz, mul_zero, Finset.sum_const_zero]
  norm_num [rhs]
  ring

theorem sourceNorm_reference (seed : Coordinates) (hseed : realA *ᵥ seed = rhs) :
    sourceNorm HighParameters.reference seed = D.real := by
  have h := lagrangian_feasible HighParameters.reference seed (by rwa [coefficients_reference])
  rw [lagrangian_reference, target_reference] at h
  linarith

theorem analytic_objectiveCoeff (θ : Param) (h0 : θ 0 ≠ 0) (h5 : θ 5 ≠ 0) (k : Fin 43) :
    AnalyticAt ℝ (fun t => objectiveCoeff t k) θ := by
  unfold objectiveCoeff
  split_ifs
  · exact analytic_bilinearCoeff (analytic_position θ h0 h5 0) (analytic_position θ h0 h5 0) _
  · exact analyticAt_const

theorem analytic_dualCoeff_reference (k : Fin 43) :
    AnalyticAt ℝ (fun θ => dualCoeff θ k) HighParameters.reference := by
  have h0 : HighParameters.reference 0 ≠ 0 := by change (1 : ℝ) ≠ 0; norm_num
  have h5 : HighParameters.reference 5 ≠ 0 := by change (1 : ℝ) ≠ 0; norm_num
  have ha := analytic_coefficients HighParameters.reference h0 h5
  have ho := analytic_objectiveCoeff HighParameters.reference h0 h5 k
  unfold dualCoeff
  fun_prop

theorem analytic_target_reference : AnalyticAt ℝ target HighParameters.reference := by
  have hq : rq ≠ 0 := ne_of_gt (by simpa only [rq, HighVariation.real_q] using ClockSplit.q_positive)
  unfold target
  fun_prop (disch := change rq * 1 ≠ 0; simpa using hq)

/-- At the reference parameter, the derivative contributed by the moving Gram
coordinates vanishes. No derivative or stationarity is assumed for the solution. -/
theorem moving_lagrangian_hasDerivAt {θ : ℝ → Param} {η : ℝ → Coordinates} {d : ℝ}
    (hθ : DifferentiableAt ℝ θ 0) (hθ0 : θ 0 = HighParameters.reference)
    (hη : ∀ k, DifferentiableAt ℝ (fun t => η t k) 0)
    (hd : HasDerivAt (fun t => lagrangian (θ t) (η 0)) d 0) :
    HasDerivAt (fun t => lagrangian (θ t) (η t)) d 0 := by
  have hc (k : Fin 43) : DifferentiableAt ℝ (fun t => dualCoeff (θ t) k) 0 := by
    have ha : DifferentiableAt ℝ (fun θ => dualCoeff θ k) (θ 0) := by
      rw [hθ0]; exact (analytic_dualCoeff_reference k).differentiableAt
    exact ha.comp 0 hθ
  have hz (k : Fin 43) : HasDerivAt
      (fun t => dualCoeff (θ t) k * (η t k - η 0 k)) 0 0 := by
    convert! (hc k).hasDerivAt.mul ((hη k).hasDerivAt.sub_const (η 0 k)) using 1
    rw [hθ0, dualCoeff_reference]
    ring
  have he := HasDerivAt.sum (u := Finset.univ) (fun k _ => hz k)
  have hh := hd.add he
  simp only [Finset.sum_const_zero, add_zero] at hh
  convert! hh using 1
  funext t
  simp only [Pi.add_apply, Finset.sum_apply, lagrangian, mul_sub, Finset.sum_sub_distrib]
  ring

theorem solution_objective_hasDerivAt {θ : ℝ → Param}
    (hθ : DifferentiableAt ℝ θ 0) (hθ0 : θ 0 = HighParameters.reference)
    (seed : Coordinates) (hseed : realA *ᵥ seed = rhs) :
    HasDerivAt (fun t => target (θ t) - sourceNorm (θ t) (solution seed (θ t)))
      (deriv (fun t => lagrangian (θ t) seed) 0) 0 := by
  have hs0 : solution seed (θ 0) = seed := by rw [hθ0, solution_reference seed hseed]
  have hη (k : Fin 43) : DifferentiableAt ℝ (fun t => solution seed (θ t) k) 0 := by
    have ha : DifferentiableAt ℝ (fun θ => solution seed θ k) (θ 0) := by
      rw [hθ0]; exact (analytic_solution_reference seed k).differentiableAt
    exact ha.comp 0 hθ
  have hc (k : Fin 43) : DifferentiableAt ℝ (fun t => dualCoeff (θ t) k) 0 := by
    have ha : DifferentiableAt ℝ (fun θ => dualCoeff θ k) (θ 0) := by
      rw [hθ0]; exact (analytic_dualCoeff_reference k).differentiableAt
    exact ha.comp 0 hθ
  have ht : DifferentiableAt ℝ (fun t => target (θ t)) 0 := by
    have ha : DifferentiableAt ℝ target (θ 0) := by
      rw [hθ0]; exact analytic_target_reference.differentiableAt
    exact ha.comp 0 hθ
  have hf : DifferentiableAt ℝ (fun t => lagrangian (θ t) seed) 0 := by
    unfold lagrangian
    fun_prop
  have hm := moving_lagrangian_hasDerivAt hθ hθ0 hη
    (show HasDerivAt (fun t => lagrangian (θ t) (solution seed (θ 0)))
      (deriv (fun t => lagrangian (θ t) seed) 0) 0 by rw [hs0]; exact hf.hasDerivAt)
  apply hm.congr_of_eventuallyEq
  have he := (hθ.continuousAt.tendsto.eventually (hθ0 ▸ eventually_solution_satisfies seed))
  filter_upwards [he] with t ht
  exact (lagrangian_feasible (θ t) (solution seed (θ t)) ht).symm

def logScore (seed : Coordinates) (θ : Param) : ℝ :=
  Real.log (target θ / sourceNorm θ (solution seed θ))

theorem logScore_reference (seed : Coordinates) (hseed : realA *ᵥ seed = rhs) :
    logScore seed HighParameters.reference = 0 := by
  simp only [logScore, solution_reference seed hseed, sourceNorm_reference seed hseed,
    target_reference, div_self (ne_of_gt D_positive), Real.log_one]

/-- The derivative of the actual logarithmic norm ratio along any differentiable
parameter curve is the fixed-Gram Lagrangian derivative divided by D*. -/
theorem solution_logScore_hasDerivAt {θ : ℝ → Param}
    (hθ : DifferentiableAt ℝ θ 0) (hθ0 : θ 0 = HighParameters.reference)
    (seed : Coordinates) (hseed : realA *ᵥ seed = rhs) :
    HasDerivAt (fun t => logScore seed (θ t))
      (deriv (fun t => lagrangian (θ t) seed) 0 / D.real) 0 := by
  have ht : DifferentiableAt ℝ (fun t => target (θ t)) 0 := by
    have ha : DifferentiableAt ℝ target (θ 0) := by
      rw [hθ0]; exact analytic_target_reference.differentiableAt
    exact ha.comp 0 hθ
  have hd := solution_objective_hasDerivAt hθ hθ0 seed hseed
  have hn : HasDerivAt (fun t => sourceNorm (θ t) (solution seed (θ t)))
      (deriv (fun t => target (θ t)) 0 - deriv (fun t => lagrangian (θ t) seed) 0) 0 := by
    convert! ht.hasDerivAt.sub hd using 1
    funext t
    simp
  have ht0 : target (θ 0) = D.real := by rw [hθ0, target_reference]
  have hn0 : sourceNorm (θ 0) (solution seed (θ 0)) = D.real := by
    rw [hθ0, solution_reference seed hseed, sourceNorm_reference seed hseed]
  have hnne : sourceNorm (θ 0) (solution seed (θ 0)) ≠ 0 := by rw [hn0]; exact ne_of_gt D_positive
  have hrne : target (θ 0) / sourceNorm (θ 0) (solution seed (θ 0)) ≠ 0 := by
    rw [ht0, hn0, div_self (ne_of_gt D_positive)]; norm_num
  convert! (ht.hasDerivAt.div hn hnne).log hrne using 1
  simp only [Pi.div_apply]
  rw [ht0, hn0]
  field_simp
  ring

end
end SilverAudit.HighNeighborhood
