-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TaperBounds
import SilverAudit.ExponentialDominance

namespace SilverAudit.Arc
open Set Filter
noncomputable section
set_option maxHeartbeats 800000

def scaleCoefficient (K : ℝ) : ℝ := 2+36*(1/K+1)*K^2

theorem scale_curvatures (d K u : ℝ) (hd : 2 ≤ d) (hK : 0 < K)
    (hu1 : 1 ≤ u) (huK : 1/K ≤ u) (hKu : 16*K ≤ u) :
    0 < K/u ∧ K/u ≤ 1/16 ∧ 0 < u^(-d) ∧ u^(-d) ≤ K/u := by
  have hu : 0 < u := zero_lt_one.trans_le hu1
  have hε : 0 < u^(-d) := Real.rpow_pos_of_pos hu _
  have hpow : u^(-d) ≤ 1/u^2 := by
    have hh := Real.rpow_le_rpow_of_exponent_le hu1 (show -d ≤ (-2 : ℝ) by linarith)
    simpa only [Real.rpow_neg hu.le,Real.rpow_two,one_div] using hh
  have hmul : 1 ≤ u*K := by
    have hh := (div_le_iff₀ hK).mp huK
    exact hh
  have hquot : 1/u^2 ≤ K/u := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hu) hu).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hmul) hu.le]
  refine ⟨div_pos hK hu,(div_le_iff₀ hu).mpr (by linarith),hε,hpow.trans hquot⟩

theorem scale_polynomial_bound (d K u : ℝ) (hd : 2 ≤ d) (hK : 0 < K) (hu1 : 1 ≤ u) :
    ((K/u)⁻¹+(u^(-d))⁻¹^2)*((K/u)/(u^(-d)))^2 ≤
      (1/K+1)*K^2*u^(4*d) := by
  have hu : 0 < u := zero_lt_one.trans_le hu1
  have hp : 0 < u^d := Real.rpow_pos_of_pos hu _
  have hpow : (u^d)^2=u^(2*d) := by
    rw [show 2*d=d*(2 : ℕ) by norm_num; ring,Real.rpow_mul_natCast hu.le]
  have hε : (u^(-d))⁻¹=u^d := by rw [Real.rpow_neg hu.le,inv_inv]
  have hk : (K/u)⁻¹=u/K := by field_simp
  have hfirst : (K/u)⁻¹+(u^(-d))⁻¹^2 ≤ (1/K+1)*u^(2*d) := by
    rw [hk,hε,hpow]
    have hh := Real.rpow_le_rpow_of_exponent_le hu1 (show (1 : ℝ) ≤ 2*d by linarith)
    rw [Real.rpow_one] at hh
    have hm := div_le_div_of_nonneg_right hh hK.le
    calc
      u/K+u^(2*d) ≤ u^(2*d)/K+u^(2*d) := add_le_add hm le_rfl
      _ = _ := by ring
  have hsecond : ((K/u)/(u^(-d)))^2 ≤ K^2*u^(2*d) := by
    rw [div_eq_mul_inv,hε,mul_pow,div_pow]
    rw [hpow]
    have hh : 1 ≤ u^2 := by nlinarith
    have hm : K^2/u^2 ≤ K^2 := (div_le_iff₀ (sq_pos_of_pos hu)).mpr (by nlinarith [mul_nonneg (sq_nonneg K) (sub_nonneg.mpr hh)])
    exact mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hu.le (2*d))
  have hh := mul_le_mul hfirst hsecond (sq_nonneg _) (by positivity)
  have he : ((1/K+1)*u^(2*d))*(K^2*u^(2*d))=(1/K+1)*K^2*u^(4*d) := by
    rw [show 4*d=2*d+2*d by ring,Real.rpow_add hu]
    ring
  exact hh.trans_eq he

theorem scaled_domain_size (d K u X W : ℝ) (hd : 2 ≤ d) (hK : 0 < K)
    (hu1 : 1 ≤ u) (huK : 1/K ≤ u) (hKu : 16*K ≤ u)
    (hW : W ≤ taperRadius (K/u) (u^(-d)) 0*terminalAngle (u^(-d))*Real.exp (turnClock (K/u) (u^(-d))))
    (hX : X=taperRadius (K/u) (u^(-d)) 0+W/(K/u)) :
    X+W/(u^(-d))^2 ≤ scaleCoefficient K*u^(4*d)*Real.exp ((Real.pi/(2*K))*u) := by
  have hu : 0 < u := zero_lt_one.trans_le hu1
  have hcurv := scale_curvatures d K u hd hK hu1 huK hKu
  have hh := taper_domain_size_upper (K/u) (u^(-d)) X W hcurv.1 hcurv.2.1 hcurv.2.2.1 hcurv.2.2.2 hW hX
  have hpoly := scale_polynomial_bound d K u hd hK hu1
  have he : Real.pi/(2*(K/u))=(Real.pi/(2*K))*u := by field_simp <;> ring
  rw [he] at hh
  have hm := mul_le_mul_of_nonneg_right hpoly (Real.exp_pos ((Real.pi/(2*K))*u)).le
  have hpow : 1 ≤ u^(4*d) := Real.one_le_rpow hu1 (by linarith)
  have hexp : 1 ≤ Real.exp ((Real.pi/(2*K))*u) := Real.one_le_exp (by positivity)
  have hone := mul_le_mul hpow hexp (by norm_num : (0 : ℝ) ≤ 1) (by positivity)
  unfold scaleCoefficient
  nlinarith

end
end SilverAudit.Arc
