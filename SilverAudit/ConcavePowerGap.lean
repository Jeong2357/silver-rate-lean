-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.SilverConstants
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace SilverAudit.Calculus
open Set
noncomputable section
set_option maxHeartbeats 1400000

/-- Decreasing increments follow directly from the two convex-combination
inequalities; differentiability is unnecessary. -/
theorem concave_decreasing_increment (f : ℝ → ℝ) (hf : ConcaveOn ℝ (Ici 0) f)
    (x y δ : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hδ : 0 < δ) :
    f (y+δ)-f y ≤ f (x+δ)-f x := by
  let a := δ/(y-x+δ)
  let b := (y-x)/(y-x+δ)
  have hden : 0 < y-x+δ := by linarith
  have ha : 0 ≤ a := (div_pos hδ hden).le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hxy) hden.le
  have hab : a+b=1 := by dsimp [a,b]; field_simp <;> ring
  have h1 := hf.2 hx (show 0 ≤ y+δ by linarith) hb ha (by linarith : b+a=1)
  have h2 := hf.2 hx (show 0 ≤ y+δ by linarith) ha hb hab
  have he1 : b*x+a*(y+δ)=x+δ := by dsimp [a,b]; field_simp <;> ring
  have he2 : a*x+b*(y+δ)=y := by dsimp [a,b]; field_simp <;> ring
  change b*f x+a*f (y+δ) ≤ f (b*x+a*(y+δ)) at h1
  change a*f x+b*f (y+δ) ≤ f (a*x+b*(y+δ)) at h2
  rw [he1] at h1
  rw [he2] at h2
  nlinarith [congrArg (fun t : ℝ => t*f x) hab,congrArg (fun t : ℝ => t*f (y+δ)) hab]

def powerGap (a b : ℝ) : ℝ := 2-(2 : ℝ)^(a/b)

theorem powerGap_positive (a b : ℝ) (ha : 0 < a) (hab : a < b) : 0 < powerGap a b := by
  have hb : 0 < b := ha.trans hab
  have hp : a/b < 1 := (div_lt_one hb).mpr hab
  have ht := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hp
  norm_num only [Real.rpow_one] at ht
  exact sub_pos.mpr ht

/-- An explicit uniform gap replaces the compactness argument over ratios. -/
theorem uniform_power_gap (a b x y z : ℝ) (ha : 0 < a) (hab : a < b)
    (hy : 0 < y) (hyx : y ≤ x) (hz : 0 ≤ z) (hbound : z^b ≤ x^b+y^b) :
    z^a ≤ x^a+y^a-powerGap a b*y^a := by
  have hb : 0 < b := ha.trans hab
  have hx : 0 < x := hy.trans_le hyx
  let p := a/b
  have hp0 : 0 < p := div_pos ha hb
  have hp1 : p < 1 := (div_lt_one hb).mpr hab
  have hbp : b*p=a := by dsimp [p]; field_simp
  have hY := Real.rpow_pos_of_pos hy b
  have hXY := Real.rpow_le_rpow hy.le hyx hb.le
  have hc := concave_decreasing_increment (fun t => t^p)
    (Real.concaveOn_rpow hp0.le hp1.le) (y^b) (x^b) (y^b) hY.le hXY hY
  have hpower := Real.rpow_le_rpow (Real.rpow_nonneg hz b) hbound hp0.le
  rw [← Real.rpow_mul hz,hbp] at hpower
  have hX : (x^b)^p=x^a := by rw [← Real.rpow_mul hx.le,hbp]
  have hY' : (y^b)^p=y^a := by rw [← Real.rpow_mul hy.le,hbp]
  have hdouble : (y^b+y^b)^p=(2 : ℝ)^p*y^a := by
    rw [show y^b+y^b=2*y^b by ring,Real.mul_rpow (by norm_num) hY.le,hY']
  rw [hX,hY',hdouble] at hc
  unfold powerGap
  dsimp only [p] at hc
  nlinarith

/-- A power increment above y has a tangent bound at y. -/
theorem rpow_increment_bound (a y x d : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hy : 0 < y) (hyx : y ≤ x) (hd : 0 ≤ d) :
    (x+d)^a-x^a ≤ a*y^(a-1)*d := by
  have hx : 0 < x := hy.trans_le hyx
  have hn : 0 ≤ d/x := div_nonneg hd hx.le
  have hbern := rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ d/x) ha ha1
  have hmul := mul_le_mul_of_nonneg_left hbern (Real.rpow_nonneg hx.le a)
  have hnorm : x*(1+d/x)=x+d := by field_simp <;> ring
  rw [← Real.mul_rpow hx.le (by linarith : 0 ≤ 1+d/x),hnorm] at hmul
  have hid : x^a*(1+a*(d/x))-x^a=a*x^(a-1)*d := by
    rw [Real.rpow_sub_one hx.ne']
    ring
  have hlocal : (x+d)^a-x^a ≤ a*x^(a-1)*d := by linarith
  have hmono := Real.rpow_le_rpow_of_nonpos hy hyx (by linarith : a-1 ≤ 0)
  exact hlocal.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono ha) hd)

end
end SilverAudit.Calculus
