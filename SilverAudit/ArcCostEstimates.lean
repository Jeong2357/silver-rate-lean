-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ArcCostBasic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Pi.Bounds

namespace SilverAudit.ArcCost
open Set SilverAudit.Arc
noncomputable section
set_option maxHeartbeats 800000

theorem c_upper (k : Curvature) : c k ≤ 1+3*k.val := by
  have hk := k.property.1
  have hkm := k.property.2
  have hθ := terminalAngle_bounds (2*k.val) (by positivity)
  have hθ2 : terminalAngle (2*k.val) ≤ 2 := by linarith [Real.pi_lt_four]
  have hroot : Real.sqrt (1+(2*k.val)^2) ≤ 1+2*k.val^2 := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1+(2*k.val)^2),Real.sqrt_nonneg (1+(2*k.val)^2),sq_nonneg (k.val^2)]
  have he : Real.exp (k.val*terminalAngle (2*k.val)) ≤ 1/(1-2*k.val) := by
    have harg : k.val*terminalAngle (2*k.val) ≤ 2*k.val := by nlinarith
    exact (Real.exp_le_exp.mpr harg).trans
      (Real.exp_bound_div_one_sub_of_interval (x := 2*k.val) (by positivity) (by linarith))
  have hden : 0 < 1-2*k.val := by linarith
  have hh : c k ≤ (1+2*k.val^2)/(1-2*k.val) := by
    change Real.sqrt (1+(2*k.val)^2)*Real.exp (k.val*(terminalAngle (2*k.val)-0)) ≤ _
    rw [sub_zero]
    calc
      _ ≤ (1+2*k.val^2)*(1/(1-2*k.val)) := mul_le_mul hroot he (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  apply hh.trans
  apply (div_le_iff₀ hden).mpr
  nlinarith [mul_nonneg hk.le (show 0 ≤ 1-8*k.val by linarith)]

theorem c_le_two (k : Curvature) : c k ≤ 2 := by
  have h := c_upper k
  have hk := k.property.2
  linarith

theorem H_upper (k : Curvature) : H k ≤ 10*k.val⁻¹*Real.exp (Real.pi/(2*k.val)) := by
  have hk := k.property.1
  have hk1 : k.val ≤ 1 := k.property.2.trans (by norm_num)
  have hinv : 1 ≤ k.val⁻¹ := (one_le_inv₀ hk).mpr hk1
  have ht := terminalAngle_bounds (2*k.val) (by positivity)
  have ht2 : terminalAngle (2*k.val) ≤ 2 := by linarith [Real.pi_lt_four]
  have harg : terminalAngle (2*k.val)/k.val ≤ Real.pi/(2*k.val) := by
    have hh := div_le_div_of_nonneg_right ht.2.le hk.le
    calc
      _ ≤ (Real.pi/2)/k.val := hh
      _ = _ := by ring
  let E := Real.exp (Real.pi/(2*k.val))
  have hE : 1 ≤ E := Real.one_le_exp (by positivity : 0 ≤ Real.pi/(2*k.val))
  have he := Real.exp_le_exp.mpr harg
  have hc := c_le_two k
  have hcp := c_positive k
  have hmul : c k*(1+k.val⁻¹)*terminalAngle (2*k.val)*Real.exp (terminalAngle (2*k.val)/k.val) ≤
      2*(2*k.val⁻¹)*2*E := by
    gcongr <;> linarith
  have hce : c k ≤ 2*k.val⁻¹*E := by
    have hh := mul_le_mul hinv hE (by positivity : (0 : ℝ) ≤ 1) (by positivity)
    nlinarith
  unfold H
  change c k+_ ≤ 10*k.val⁻¹*E
  nlinarith

theorem padding_upper (k : Curvature) : padding k ≤ 16*k.val⁻¹^2*Real.exp (Real.pi/(2*k.val)) := by
  have hk := k.property.1
  have hk1 : k.val ≤ 1 := k.property.2.trans (by norm_num)
  have hinv : 1 ≤ k.val⁻¹ := (one_le_inv₀ hk).mpr hk1
  let E := Real.exp (Real.pi/(2*k.val))
  have hE : 1 ≤ E := Real.one_le_exp (by positivity : 0 ≤ Real.pi/(2*k.val))
  have hEpos : 0 ≤ E := hE.trans' (by norm_num)
  have hHu : H k ≤ 10*k.val⁻¹*E := H_upper k
  have hH := H_positive k
  have hcp := c_positive k
  have hc := c_ge_one k
  have hcinv : 1/c k ≤ 1 := (div_le_one hcp).mpr hc
  have hpad : 2/c k*(2*k.val+(H k+1)/(2*k.val)) ≤ 4*k.val+(H k+1)*k.val⁻¹ := by
    have hh := mul_le_mul_of_nonneg_right hcinv (show 0 ≤ 2*(2*k.val+(H k+1)/(2*k.val)) by positivity)
    calc
      _ = (1/c k)*(2*(2*k.val+(H k+1)/(2*k.val))) := by ring
      _ ≤ 1*(2*(2*k.val+(H k+1)/(2*k.val))) := hh
      _ = _ := by ring
  have hm := mul_le_mul_of_nonneg_right hHu (inv_nonneg.mpr hk.le)
  have hprod : 1 ≤ k.val⁻¹^2*E := by nlinarith [mul_nonneg (sq_nonneg k.val⁻¹) (sub_nonneg.mpr hE)]
  have hcross : k.val⁻¹ ≤ k.val⁻¹^2*E := by
    have hsq : k.val⁻¹ ≤ k.val⁻¹^2 := by nlinarith
    have hh := mul_le_mul_of_nonneg_left hE (sq_nonneg k.val⁻¹)
    nlinarith
  unfold padding
  apply max_le
  · nlinarith
  · nlinarith

end
end SilverAudit.ArcCost
