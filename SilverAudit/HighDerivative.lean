-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighCurve
import SilverAudit.HighVariationAction

namespace SilverAudit.HighVariation
open SilverAudit.High SilverAudit.HighAffine Q2 Matrix
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0

def dotPath (u v : Fin 8 → ℝ → ℝ) (ξ : Fin 43 → ℝ) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, u i t * gramOf ξ i j * v j t

theorem dotPath_hasDerivAt {u v : Fin 8 → ℝ → ℝ} {u0 du v0 dv : V}
    (hu : ∀ i, Jet.Realizes (u i) ⟨u0 i, du i⟩)
    (hv : ∀ j, Jet.Realizes (v j) ⟨v0 j, dv j⟩) (ξ : Fin 43 → ℝ) :
    HasDerivAt (dotPath u v ξ) (dotOf du v0 ξ + dotOf u0 dv ξ) 0 := by
  have hij (i j : Fin 8) :
      HasDerivAt (fun t => u i t * gramOf ξ i j * v j t)
        ((du i).real * gramOf ξ i j * (v0 j).real +
          (u0 i).real * gramOf ξ i j * (dv j).real) 0 := by
    convert! ((hu i).2.mul_const (gramOf ξ i j)).mul (hv j).2 using 1
    rw [(hu i).1, (hv j).1]
  have hs := HasDerivAt.sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.sum (u := Finset.univ) (fun j _ => hij i j))
  convert! hs using 1
  simp only [dotOf, Finset.sum_add_distrib]

theorem gramOf_symmetric (ξ : Fin 43 → ℝ) (i j : Fin 8) : gramOf ξ i j = gramOf ξ j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem dotOf_comm (u v : V) (ξ : Fin 43 → ℝ) : dotOf u v ξ = dotOf v u ξ := by
  unfold dotOf
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [gramOf_symmetric ξ j i]
  ring

def gradientDifference (a : Fin 16) (i j k : Fin 8) (t : ℝ) : ℝ :=
  gradPath a i k t - gradPath a j k t

theorem gradientDifference_realizes (a : Fin 16) (i j k : Fin 8) :
    Jet.Realizes (gradientDifference a i j k)
      ⟨grad i k - grad j k, dGrad a i k - dGrad a j k⟩ := by
  constructor
  · change gradPath a i k 0 - gradPath a j k 0 = _
    rw [(gradPath_realizes a i k).1, (gradPath_realizes a j k).1]
    exact (Q2.real_sub _ _).symm
  · convert! (gradPath_realizes a i k).2.sub (gradPath_realizes a j k).2 using 1
    exact Q2.real_sub _ _

def fixedTerm (ξ : Fin 43 → ℝ) : ℝ :=
  (∑ i : Fin 7, (weights ⟨i.val, by omega⟩).real * offset ξ i.castSucc) +
  (∑ r : Fin 16, (weights ⟨7+r.val, by omega⟩).real *
    (-offset ξ (pair r).1 + offset ξ (pair r).2)) +
  D.real * (dotOf Y Y ξ - 1)

/-- The paper's dual expression, evaluated on the actual exponential split curves.
Gram entries and intercepts are fixed along this path. -/
def lagrangianPath (a : Fin 16) (ξ : Fin 43 → ℝ) (t : ℝ) : ℝ :=
  (∑ r : Fin 16, (weights ⟨7+r.val, by omega⟩).real *
    dotPath (gradientDifference a (pair r).1 (pair r).2) (endpointPath a (pair r).1) ξ t) +
  fixedTerm ξ - dotPath (positionPath a 0) (positionPath a 0) ξ t + targetPath a t

theorem lagrangianPath_hasDerivAt (a : Fin 16) (ξ : Fin 43 → ℝ) :
    HasDerivAt (lagrangianPath a ξ) (linearAction a ξ + (constant a).real) 0 := by
  have hr (r : Fin 16) :=
    (dotPath_hasDerivAt (gradientDifference_realizes a (pair r).1 (pair r).2)
      (endpointPath_realizes a (pair r).1) ξ).const_mul (weights ⟨7+r.val, by omega⟩).real
  have hs := HasDerivAt.sum (u := Finset.univ) (fun r _ => hr r)
  have hx := dotPath_hasDerivAt (positionPath_realizes a 0) (positionPath_realizes a 0) ξ
  convert! ((hs.add_const (fixedTerm ξ)).sub hx).add (targetPath_hasDerivAt a) using 1
  rw [linear_action_formula, dotOf_comm (dPosition a 0) (x 0)]
  dsimp [variationExpression]
  ring

/-- All sixteen entries of the displayed first-derivative table are actual real derivatives. -/
theorem reference_lagrangian_derivative (a : Fin 16) :
    HasDerivAt (lagrangianPath a (fun k => (xi0 k).real)) (publishedVariation a).real 0 := by
  have h := lagrangianPath_hasDerivAt a (fun k => (xi0 k).real)
  rw [show linearAction a (fun k => (xi0 k).real) + (constant a).real =
    (publishedVariation a).real from real_reference_variation a] at h
  exact h

/-- The seven gain derivatives can be changed independently while preserving
all twenty-five homogeneous affine constraints. -/
theorem independent_gain_derivatives (v : Fin 7 → ℝ) :
    ∃ ζ : Fin 43 → ℝ, realA *ᵥ ζ = 0 ∧ ∀ i : Fin 7,
      HasDerivAt (lagrangianPath (gammaRow i) (fun k => (xi0 k).real + ζ k))
        ((publishedVariation (gammaRow i)).real + v i) 0 := by
  obtain ⟨ζ, hz, hv⟩ := linearized_surjective_on_kernel v
  refine ⟨ζ, hz, fun i => ?_⟩
  have h := lagrangianPath_hasDerivAt (gammaRow i) (fun k => (xi0 k).real + ζ k)
  have hi := congrFun hv i
  change (∑ k, (linearized (gammaRow i) k).real * ζ k) = v i at hi
  have hb := real_reference_variation (gammaRow i)
  convert! h using 1
  dsimp [linearAction]
  simp only [mul_add, Finset.sum_add_distrib]
  linarith

theorem reference_affine_feasible :
    realA *ᵥ (fun k => (xi0 k).real) = (fun i => if i = 23 then 1 else 0) := by
  funext i
  have h := congrArg Q2.real (reference_affine_certificate i)
  simpa only [Matrix.mulVec, dotProduct, Q2.real_sum, Q2.real_mul,
    apply_ite Q2.real, Q2.real_one, Q2.real_zero, realA] using h

/-- A point in the actual affine solution set with any prescribed seven gain derivatives. -/
theorem affine_gain_derivatives (v : Fin 7 → ℝ) :
    ∃ ξ : Fin 43 → ℝ,
      realA *ᵥ ξ = (fun i => if i = 23 then 1 else 0) ∧ ∀ i : Fin 7,
      HasDerivAt (lagrangianPath (gammaRow i) ξ)
        ((publishedVariation (gammaRow i)).real + v i) 0 := by
  obtain ⟨ζ, hz, hd⟩ := independent_gain_derivatives v
  refine ⟨fun k => (xi0 k).real + ζ k, ?_, hd⟩
  change realA *ᵥ ((fun k => (xi0 k).real) + ζ) = _
  rw [Matrix.mulVec_add, reference_affine_feasible, hz, add_zero]

end
end SilverAudit.HighVariation
