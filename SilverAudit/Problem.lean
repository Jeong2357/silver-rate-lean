-- SPDX-License-Identifier: GPL-3.0-only
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ENNReal.Real

/-! The original mathematical target. This file defines the target and does not
assert that it has been proved. In particular, `SharpLowerBound` is a proposition,
not an axiom or a theorem. The supremum is in ENNReal to avoid any implicit
boundedness assumption in a real-valued supremum. -/
namespace SilverAudit.Problem

abbrev Space (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

def iterate {m : ℕ} (h : List ℝ) (g : Space m → Space m) (x₀ : Space m) : Space m :=
  h.foldl (fun x a => x - a • g x) x₀

def Admissible {m : ℕ} (f : Space m → ℝ) (g : Space m → Space m) : Prop :=
  ConvexOn ℝ Set.univ f ∧
  (∀ x, HasGradientAt f (g x) x) ∧
  ∀ x y, ‖g x - g y‖ ≤ ‖x - y‖

def realizedErrors (h : List ℝ) : Set ℝ :=
  {r | ∃ (m : ℕ) (f : Space m → ℝ) (g : Space m → Space m) (x₀ xstar : Space m),
    Admissible f g ∧ (∀ x, f xstar ≤ f x) ∧ x₀ ≠ xstar ∧
    r = 2 * (f (iterate h g x₀) - f xstar) / ‖x₀ - xstar‖ ^ 2}

noncomputable def worstCase (h : List ℝ) : ENNReal :=
  ⨆ r : realizedErrors h, ENNReal.ofReal r.val

noncomputable def silverExponent : ℝ := Real.log (1 + Real.sqrt 2) / Real.log 2

def SharpLowerBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ h : List ℝ,
    ENNReal.ofReal (c * ((h.length : ℝ) + 1) ^ (-silverExponent)) ≤ worstCase h

end SilverAudit.Problem
