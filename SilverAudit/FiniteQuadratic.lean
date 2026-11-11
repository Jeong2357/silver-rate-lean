-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.FiniteHorizon
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Mul

namespace SilverAudit.FiniteHorizon

theorem quadratic_fold (s : ℝ) (h : List ℝ) (x : ℝ) :
    h.foldl (fun x a => x - a * (s * x)) x = quadraticTrajectory s h * x := by
  induction h generalizing x with
  | nil => simp [quadraticTrajectory]
  | cons a h ih =>
    simp only [List.foldl_cons, ih, quadraticTrajectory]
    ring

/-- Actual differentiable, convex, 1-smooth scalar witnesses, with minimizer 0
and initial point 1. There are no assumptions on the signs of the steps. -/
theorem finite_horizon_smooth_convex_witness (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ h : List ℝ, h.length = n →
      ∃ f g : ℝ → ℝ,
        ConvexOn ℝ Set.univ f ∧
        (∀ x, HasDerivAt f (g x) x) ∧
        (∀ x y, |g x - g y| ≤ |x - y|) ∧
        (∀ x, 0 ≤ f x) ∧ f 0 = 0 ∧
        c ≤ 2 * f (h.foldl (fun x a => x - a * g x) 1) := by
  obtain ⟨c, hc, hbound⟩ := finite_horizon_quadratic_bound n
  refine ⟨c, hc, ?_⟩
  intro h hn
  obtain ⟨s, hs, hs1, hcost⟩ := hbound h hn
  have hs0 : 0 ≤ s := by linarith
  let f : ℝ → ℝ := fun x => (s / 2) * x ^ 2
  let g : ℝ → ℝ := fun x => s * x
  refine ⟨f, g, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((even_two : Even (2 : ℕ)).convexOn_pow (𝕜 := ℝ)).smul (by positivity)
  · intro x
    convert! (((hasDerivAt_id x).pow 2).const_mul (s / 2)) using 1
    dsimp [f, g]
    ring
  · intro x y
    dsimp [g]
    rw [← mul_sub, abs_mul, abs_of_nonneg hs0]
    exact mul_le_of_le_one_left (abs_nonneg _) hs1
  · intro x
    dsimp [f]
    positivity
  · simp [f]
  · change c ≤ 2 * ((s / 2) * (h.foldl (fun x a => x - a * (s * x)) 1) ^ 2)
    rw [quadratic_fold, mul_one]
    nlinarith

end SilverAudit.FiniteHorizon
