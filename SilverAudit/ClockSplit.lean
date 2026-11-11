-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.Quadratic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace SilverAudit.ClockSplit
noncomputable section

def q : ℝ := Real.sqrt 2 - 1

def fraction (γ σ : ℝ) : ℝ :=
  1 / (Real.cosh σ + Real.sqrt ((Real.cosh σ)^2 + Real.exp γ))

theorem q_positive : 0 < q := by
  have := Q2.sqrt_two_lower
  dsimp [q]
  linarith

theorem q_equation : q^2 + 2*q = 1 := by
  dsimp [q]
  nlinarith [Q2.sqrt_two_sq]

theorem q_inverse : 1 / (1 + Real.sqrt 2) = q := by
  have hs : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
  apply (div_eq_iff (by positivity : (1 : ℝ) + Real.sqrt 2 ≠ 0)).mpr
  dsimp [q]
  nlinarith [Q2.sqrt_two_sq]

@[simp] theorem fraction_zero : fraction 0 0 = q := by
  norm_num [fraction]
  simpa only [one_div] using q_inverse

/-- The split fraction is differentiated as a real function, not as a numerical certificate. -/
theorem fraction_hasDerivAt (γ σ : ℝ) :
    HasDerivAt (fun t : ℝ => fraction (γ*t) (σ*t))
      (-q^2 * Real.sqrt 2 / 4 * γ) 0 := by
  have hg : HasDerivAt (fun t : ℝ => γ*t) γ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul γ
  have hs : HasDerivAt (fun t : ℝ => σ*t) σ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul σ
  have hc : HasDerivAt (fun t : ℝ => Real.cosh (σ*t)) 0 0 := by
    simpa using hs.cosh
  have he : HasDerivAt (fun t : ℝ => Real.exp (γ*t)) γ 0 := by
    simpa using hg.exp
  have hr := ((hc.pow 2).add he).sqrt (by norm_num)
  have hd := hc.add hr
  have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div hd (by norm_num; positivity)
  convert! h using 1
  simp only [Pi.add_apply, Pi.pow_apply, mul_zero, Real.cosh_zero, Real.exp_zero,
    one_pow, one_add_one_eq_two, mul_one, zero_mul, zero_add, zero_sub, one_mul]
  have hsInv : (2 * Real.sqrt (2 : ℝ))⁻¹ = Real.sqrt 2 / 4 := by
    apply inv_eq_of_mul_eq_one_left
    nlinarith [Q2.sqrt_two_sq]
  have hqInv : ((1 + Real.sqrt (2 : ℝ))^2)⁻¹ = q^2 := by
    rw [← inv_pow, ← one_div, q_inverse]
  rw [div_eq_mul_inv γ, div_eq_mul_inv _ ((1 + Real.sqrt 2)^2), hsInv, hqInv]
  ring

def left (M : ℝ → ℝ) (γ σ t : ℝ) : ℝ :=
  M t * fraction (γ*t) (σ*t) * Real.exp (σ*t)

def right (M : ℝ → ℝ) (γ σ t : ℝ) : ℝ :=
  M t * fraction (γ*t) (σ*t) * Real.exp (-σ*t)

def pivot (M : ℝ → ℝ) (γ σ t : ℝ) : ℝ :=
  M t * Real.exp (γ*t) * (fraction (γ*t) (σ*t))^2

theorem left_hasDerivAt {M : ℝ → ℝ} {m' : ℝ} (hM : HasDerivAt M m' 0) (γ σ : ℝ) :
    HasDerivAt (left M γ σ)
      (m' * q + M 0 * (-q^2 * Real.sqrt 2 / 4 * γ) + M 0 * q * σ) 0 := by
  have hs : HasDerivAt (fun t : ℝ => Real.exp (σ*t)) σ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul σ).exp
  convert! (hM.mul (fraction_hasDerivAt γ σ)).mul hs using 1
  simp

theorem right_hasDerivAt {M : ℝ → ℝ} {m' : ℝ} (hM : HasDerivAt M m' 0) (γ σ : ℝ) :
    HasDerivAt (right M γ σ)
      (m' * q + M 0 * (-q^2 * Real.sqrt 2 / 4 * γ) - M 0 * q * σ) 0 := by
  have hs : HasDerivAt (fun t : ℝ => Real.exp (-σ*t)) (-σ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-σ)).exp
  convert! (hM.mul (fraction_hasDerivAt γ σ)).mul hs using 1
  simp [sub_eq_add_neg]

theorem pivot_hasDerivAt {M : ℝ → ℝ} {m' : ℝ} (hM : HasDerivAt M m' 0) (γ σ : ℝ) :
    HasDerivAt (pivot M γ σ) (m' * q^2 + M 0 * q^2 * (Real.sqrt 2 / 2) * γ) 0 := by
  have he : HasDerivAt (fun t : ℝ => Real.exp (γ*t)) γ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul γ).exp
  convert! (hM.mul he).mul ((fraction_hasDerivAt γ σ).pow 2) using 1
  simp only [Pi.pow_apply, Pi.mul_apply, mul_zero, Real.exp_zero, fraction_zero, mul_one,
    Nat.cast_ofNat, Nat.reduceSub, pow_one]
  dsimp [q]
  linear_combination (M 0 * γ * (Real.sqrt 2 - 1)^2 / 2) * Q2.sqrt_two_sq

end
end SilverAudit.ClockSplit
