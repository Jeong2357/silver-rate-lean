-- SPDX-License-Identifier: GPL-3.0-only
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Exact arithmetic in Q[s]/(s²-2), with a proved interpretation in R. -/
namespace SilverAudit

structure Q2 where
  a : ℚ
  b : ℚ
  deriving DecidableEq, Repr

namespace Q2

def rat (a : ℚ) : Q2 := ⟨a, 0⟩
def s : Q2 := ⟨0, 1⟩
def add (x y : Q2) : Q2 := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : Q2) : Q2 := ⟨-x.a, -x.b⟩
def sub (x y : Q2) : Q2 := add x (neg y)
def mul (x y : Q2) : Q2 :=
  ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def inv (x : Q2) : Q2 :=
  ⟨x.a / (x.a * x.a - 2 * x.b * x.b),
   -x.b / (x.a * x.a - 2 * x.b * x.b)⟩

instance : OfNat Q2 n := ⟨rat n⟩
instance : Add Q2 := ⟨add⟩
instance : Neg Q2 := ⟨neg⟩
instance : Sub Q2 := ⟨sub⟩
instance : Mul Q2 := ⟨mul⟩
instance : Inv Q2 := ⟨inv⟩
instance : Div Q2 := ⟨fun x y => mul x (inv y)⟩

noncomputable def real (x : Q2) : ℝ := x.a + x.b * Real.sqrt 2

theorem sqrt_two_sq : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem sqrt_two_lower : (1414213562 : ℝ) / 1000000000 < Real.sqrt 2 := by
  have h := sqrt_two_sq
  have hpos := Real.sqrt_nonneg (2 : ℝ)
  nlinarith

theorem sqrt_two_upper : Real.sqrt 2 < (1414213563 : ℝ) / 1000000000 := by
  have h := sqrt_two_sq
  have hpos := Real.sqrt_nonneg (2 : ℝ)
  nlinarith

@[simp] theorem real_rat (a : ℚ) : (rat a).real = (a : ℝ) := by
  simp [real, rat]

@[simp] theorem real_zero : (0 : Q2).real = 0 := by
  change (rat 0).real = 0
  simp

@[simp] theorem real_one : (1 : Q2).real = 1 := by
  change (rat 1).real = 1
  simp

@[simp] theorem real_s : s.real = Real.sqrt 2 := by simp [real, s]

@[simp] theorem real_add (x y : Q2) : (x + y).real = x.real + y.real := by
  change (add x y).real = _
  simp only [real, add, Rat.cast_add]
  ring

@[simp] theorem real_neg (x : Q2) : (-x).real = -x.real := by
  change (neg x).real = _
  simp only [real, neg, Rat.cast_neg]
  ring

@[simp] theorem real_sub (x y : Q2) : (x - y).real = x.real - y.real := by
  change (x + -y).real = _
  rw [real_add, real_neg, sub_eq_add_neg]

@[simp] theorem real_mul (x y : Q2) : (x * y).real = x.real * y.real := by
  change (mul x y).real = _
  simp only [real, mul, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
  linear_combination -(x.b : ℝ) * (y.b : ℝ) * sqrt_two_sq

def lower (x : Q2) : ℚ :=
  x.a + min (x.b * (1414213562 / 1000000000))
             (x.b * (1414213563 / 1000000000))

def upper (x : Q2) : ℚ :=
  x.a + max (x.b * (1414213562 / 1000000000))
             (x.b * (1414213563 / 1000000000))

theorem lower_le_real (x : Q2) : (x.lower : ℝ) ≤ x.real := by
  simp only [lower, real, Rat.cast_add, Rat.cast_min, Rat.cast_mul,
    Rat.cast_div, Rat.cast_ofNat]
  by_cases hb : (0 : ℝ) ≤ x.b
  · exact add_le_add le_rfl ((min_le_left _ _).trans
      (mul_le_mul_of_nonneg_left sqrt_two_lower.le hb))
  · exact add_le_add le_rfl ((min_le_right _ _).trans
      (mul_le_mul_of_nonpos_left sqrt_two_upper.le (le_of_not_ge hb)))

theorem real_le_upper (x : Q2) : x.real ≤ (x.upper : ℝ) := by
  simp only [upper, real, Rat.cast_add, Rat.cast_max, Rat.cast_mul,
    Rat.cast_div, Rat.cast_ofNat]
  by_cases hb : (0 : ℝ) ≤ x.b
  · exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left sqrt_two_upper.le hb).trans
      (le_max_right _ _))
  · exact add_le_add le_rfl ((mul_le_mul_of_nonpos_left sqrt_two_lower.le
      (le_of_not_ge hb)).trans (le_max_left _ _))

theorem real_pos_of_lower_pos (x : Q2) (h : 0 < x.lower) : 0 < x.real := by
  exact lt_of_lt_of_le (by exact_mod_cast h) (lower_le_real x)

theorem real_nonneg_of_certificate (x : Q2) (h : x = 0 ∨ 0 < x.lower) :
    0 ≤ x.real := by
  rcases h with rfl | h
  · simp
  · exact (real_pos_of_lower_pos x h).le

theorem real_inv (x : Q2) (hn : x.a * x.a - 2 * x.b * x.b ≠ 0) :
    (x⁻¹).real = (x.real)⁻¹ := by
  have hnorm : (x.a : ℝ) * x.a - 2 * x.b * x.b ≠ 0 := by exact_mod_cast hn
  have hx : x.real ≠ 0 := by
    intro h
    apply hnorm
    dsimp [real] at h
    linear_combination (x.a - x.b * Real.sqrt 2) * h + x.b * x.b * sqrt_two_sq
  apply mul_right_cancel₀ hx
  rw [inv_mul_cancel₀ hx]
  change (inv x).real * x.real = 1
  simp only [real, inv, Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat,
    Rat.cast_neg]
  have hn' : (x.a : ℝ) ^ 2 - 2 * (x.b : ℝ) ^ 2 ≠ 0 := by
    simpa only [pow_two, mul_assoc] using hnorm
  field_simp [hn']
  linear_combination -(x.b : ℝ) * x.b * sqrt_two_sq

end Q2
end SilverAudit
