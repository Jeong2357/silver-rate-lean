-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ArcSupport
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Convex.Topology

namespace SilverAudit.Arc
open Set
noncomputable section
set_option maxHeartbeats 400000

def terminalAngle (ε : ℝ) : ℝ := Real.arctan (1/ε)
def constantRadius (k ε : ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (1+ε^2)*Real.exp (k*(terminalAngle ε-t))

theorem terminalAngle_bounds (ε : ℝ) (hε : 0 < ε) :
    0 < terminalAngle ε ∧ terminalAngle ε < Real.pi/2 :=
  ⟨Real.arctan_pos.mpr (by positivity),Real.arctan_lt_pi_div_two _⟩

theorem constantRadius_positive (k ε t : ℝ) : 0 < constantRadius k ε t :=
  mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _)

theorem constantRadius_derivative (k ε t : ℝ) :
    HasDerivAt (constantRadius k ε) (-k*constantRadius k ε t) t := by
  have h := ((((hasDerivAt_id t).const_sub (terminalAngle ε)).const_mul k).exp).const_mul
    (Real.sqrt (1+ε^2))
  convert! h using 1
  dsimp [constantRadius]
  ring

def constantProfile (k ε : ℝ) (hk : 0 < k) (hε : 0 < ε) : Profile (terminalAngle ε) where
  k := fun _ => k
  r := constantRadius k ε
  theta_nonnegative := (terminalAngle_bounds ε hε).1.le
  radius_positive t _ := constantRadius_positive k ε t
  curvature_positive _ _ := hk
  radius_derivative t _ := constantRadius_derivative k ε t
  angle_monotone _ _ _ _ h := by dsimp [angle]; linarith
  angle_range t ht := by
    have hθ := terminalAngle_bounds ε hε
    have hk0 := Real.arctan_pos.mpr hk
    have hk1 := Real.arctan_lt_pi_div_two k
    dsimp [angle]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem constantRadius_integral (k ε t : ℝ) : constantRadius k ε t=
    Real.sqrt (1+ε^2)*Real.exp (∫ _s in t..terminalAngle ε, k) := by
  simp only [intervalIntegral.integral_const,smul_eq_mul,constantRadius]
  congr 2
  ring

theorem terminal_radial (ε : ℝ) (hε : 0 < ε) :
    Real.sqrt (1+ε^2) • radial (terminalAngle ε)=vec ε 1 := by
  have he : ε ≠ 0 := hε.ne'
  have hs : 0 < Real.sqrt (1+ε^2) := Real.sqrt_pos.mpr (by positivity)
  have ht : Real.sqrt (1+(1/ε)^2)=Real.sqrt (1+ε^2)/ε := by
    have heq : (Real.sqrt (1+ε^2)/ε)^2=1+(1/ε)^2 := by
      rw [div_pow,Real.sq_sqrt (by positivity)]
      field_simp
      ring
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1+(1/ε)^2),
      Real.sqrt_nonneg (1+(1/ε)^2),div_nonneg hs.le hε.le]
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases i
  · change Real.sqrt (1+ε^2)*Real.cos (Real.arctan (1/ε))=ε
    rw [Real.cos_arctan,ht]
    field_simp
  · change Real.sqrt (1+ε^2)*Real.sin (Real.arctan (1/ε))=1
    rw [Real.sin_arctan,ht]
    field_simp

end
end SilverAudit.Arc
