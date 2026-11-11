-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.QuadraticLinear
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

namespace SilverAudit.Q2

def norm (x : Q2) : ℚ := x.a * x.a - 2 * x.b * x.b

theorem real_ne_zero (x : Q2) (hn : x.norm ≠ 0) : x.real ≠ 0 := by
  have hnorm : (x.a : ℝ) * x.a - 2 * x.b * x.b ≠ 0 := by exact_mod_cast hn
  intro h
  apply hnorm
  dsimp [real] at h
  linear_combination (x.a - x.b * Real.sqrt 2) * h + x.b * x.b * sqrt_two_sq

structure Jet where
  value : Q2
  rate : Q2
  deriving DecidableEq

namespace Jet
def const (x : Q2) : Jet := ⟨x,0⟩
def add (x y : Jet) : Jet := ⟨x.value+y.value,x.rate+y.rate⟩
def mul (x y : Jet) : Jet := ⟨x.value*y.value,x.rate*y.value+x.value*y.rate⟩
def inv (x : Jet) : Jet := ⟨x.value⁻¹,-x.rate*x.value⁻¹*x.value⁻¹⟩
def div (x y : Jet) : Jet := mul x (inv y)

noncomputable def Realizes (f : ℝ → ℝ) (j : Jet) : Prop :=
  f 0 = j.value.real ∧ HasDerivAt f j.rate.real 0

theorem constant (x : Q2) : Realizes (fun _ => x.real) (const x) := by
  constructor
  · rfl
  · simpa only [const, Q2.real_zero] using hasDerivAt_const (0 : ℝ) x.real

theorem add_sound {f g : ℝ → ℝ} {a b : Jet} (hf : Realizes f a) (hg : Realizes g b) :
    Realizes (fun t => f t + g t) (add a b) := by
  constructor
  · simp only [add, Q2.real_add, hf.1, hg.1]
  · convert! HasDerivAt.add hf.2 hg.2 using 1
    exact Q2.real_add _ _

theorem mul_sound {f g : ℝ → ℝ} {a b : Jet} (hf : Realizes f a) (hg : Realizes g b) :
    Realizes (fun t => f t * g t) (mul a b) := by
  constructor
  · simp only [mul, Q2.real_mul, hf.1, hg.1]
  · convert! hf.2.mul hg.2 using 1
    simp only [mul, Q2.real_add, Q2.real_mul, hf.1, hg.1]

theorem inv_sound {f : ℝ → ℝ} {a : Jet} (hf : Realizes f a) (hn : a.value.norm ≠ 0) :
    Realizes (fun t => (f t)⁻¹) (inv a) := by
  have hne : f 0 ≠ 0 := hf.1 ▸ real_ne_zero _ hn
  constructor
  · simp only [inv, hf.1, real_inv _ hn]
  · convert! hf.2.inv hne using 1
    simp only [inv, Q2.real_mul, Q2.real_neg, real_inv _ hn, hf.1,
      div_eq_mul_inv, ← inv_pow]
    ring

theorem div_sound {f g : ℝ → ℝ} {a b : Jet} (hf : Realizes f a) (hg : Realizes g b)
    (hn : b.value.norm ≠ 0) : Realizes (fun t => f t / g t) (div a b) := by
  simpa only [div_eq_mul_inv, div] using mul_sound hf (inv_sound hg hn)

end Jet
end SilverAudit.Q2
