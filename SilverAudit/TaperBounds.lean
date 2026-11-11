-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TaperClock

namespace SilverAudit.Arc
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 800000

theorem taper_radius_upper (k ε : ℝ) (hk : 0 < k) (hkmax : k ≤ 1/16)
    (hε : 0 < ε) (hεk : ε ≤ k) : taperRadius k ε 0 ≤ 1+3*k := by
  have hθ := terminalAngle_bounds ε hε
  have hθ2 : terminalAngle ε ≤ 2 := by linarith [Real.pi_lt_four]
  have hc := continuous_taperK k ε hk hε
  have hint := intervalIntegral.integral_mono_on (μ := volume) hθ.1.le (hc.intervalIntegrable 0 (terminalAngle ε))
    intervalIntegrable_const (fun t ht => (taperK_bounds k ε t hk hε ht).2.1)
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hint
  have hκ : (∫ t in 0..terminalAngle ε, taperK k ε t) ≤ 2*k := by nlinarith
  have hexp := (Real.exp_le_exp.mpr hκ).trans
    (Real.exp_bound_div_one_sub_of_interval (x := 2*k) (by positivity) (by linarith))
  have hroot : Real.sqrt (1+ε^2) ≤ 1+2*k^2 := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1+ε^2),Real.sqrt_nonneg (1+ε^2),
      mul_nonneg (sub_nonneg.mpr hεk) (show 0 ≤ k+ε by positivity),sq_nonneg (k^2)]
  have hden : 0 < 1-2*k := by linarith
  have hh : taperRadius k ε 0 ≤ (1+2*k^2)/(1-2*k) := by
    unfold taperRadius
    calc
      _ ≤ (1+2*k^2)*(1/(1-2*k)) := mul_le_mul hroot hexp (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  apply hh.trans
  apply (div_le_iff₀ hden).mpr
  nlinarith [mul_nonneg hk.le (show 0 ≤ 1-8*k by linarith)]

theorem exp_turnClock_upper (k ε : ℝ) (hk : 0 < k) (hkmax : k ≤ 1/16)
    (hε : 0 < ε) (hεk : ε ≤ k) :
    Real.exp (turnClock k ε) ≤ Real.exp (Real.pi/(2*k))*(3*k/ε)^2 := by
  have h := Real.exp_le_exp.mpr (turnClock_upper k ε hk hkmax hε hεk)
  have hB : 0 < 3*k/ε := by positivity
  have he : Real.exp (2*Real.log (3*k/ε))=(3*k/ε)^2 := by
    rw [show 2*Real.log (3*k/ε)=Real.log (3*k/ε)+Real.log (3*k/ε) by ring,
      Real.exp_add,Real.exp_log hB]
    ring
  rw [Real.exp_add,he] at h
  exact h

theorem taper_height_upper (k ε W : ℝ) (hk : 0 < k) (hkmax : k ≤ 1/16)
    (hε : 0 < ε) (hεk : ε ≤ k)
    (hW : W ≤ taperRadius k ε 0*terminalAngle ε*Real.exp (turnClock k ε)) :
    W ≤ 36*(k/ε)^2*Real.exp (Real.pi/(2*k)) := by
  have hc := taper_radius_upper k ε hk hkmax hε hεk
  have hc2 : taperRadius k ε 0 ≤ 2 := by linarith
  have hcp := taperRadius_positive k ε 0
  have hθ := terminalAngle_bounds ε hε
  have hθ2 : terminalAngle ε ≤ 2 := by linarith [Real.pi_lt_four]
  have he := exp_turnClock_upper k ε hk hkmax hε hεk
  have hh : taperRadius k ε 0*terminalAngle ε*Real.exp (turnClock k ε) ≤
      2*2*(Real.exp (Real.pi/(2*k))*(3*k/ε)^2) := by gcongr <;> linarith [hθ.1]
  apply hW.trans (hh.trans_eq ?_)
  ring

theorem taper_domain_size_upper (k ε X W : ℝ) (hk : 0 < k) (hkmax : k ≤ 1/16)
    (hε : 0 < ε) (hεk : ε ≤ k)
    (hW : W ≤ taperRadius k ε 0*terminalAngle ε*Real.exp (turnClock k ε))
    (hX : X=taperRadius k ε 0+W/k) :
    X+W/ε^2 ≤ 2+36*(k⁻¹+ε⁻¹^2)*(k/ε)^2*Real.exp (Real.pi/(2*k)) := by
  have hh := taper_height_upper k ε W hk hkmax hε hεk hW
  have hc := taper_radius_upper k ε hk hkmax hε hεk
  have hc2 : taperRadius k ε 0 ≤ 2 := by linarith
  have hcoef : 0 ≤ k⁻¹+ε⁻¹^2 := by positivity
  have hm := mul_le_mul_of_nonneg_left hh hcoef
  rw [hX]
  simp only [div_eq_mul_inv,inv_pow] at hm ⊢
  nlinarith

end
end SilverAudit.Arc
