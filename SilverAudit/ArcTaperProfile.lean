-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ArcTaperCore

namespace SilverAudit.Arc
open Set
noncomputable section
set_option maxHeartbeats 800000

def angleDerivative (h : ℝ) : ℝ := (1-2*h^2)/(2*(1+h^2))

theorem halfCot_angle_derivative (t : ℝ) (hs : Real.sin t ≠ 0) :
    HasDerivAt (fun s => angle (halfCot s) s) (angleDerivative (halfCot t)) t := by
  have h := (hasDerivAt_id t).add (halfCot_derivative t hs).arctan
  convert! h using 1
  unfold angleDerivative
  field_simp
  ring

theorem angleDerivative_pos (h : ℝ) (hh : 0 ≤ h) (hmax : h ≤ 1/16) : 0 < angleDerivative h := by
  apply div_pos _ (by positivity)
  nlinarith

theorem halfCot_angle_monotone (k Θ : ℝ) (hk : 0 < k) (hkmax : k ≤ 1/16)
    (hΘ : Θ < Real.pi/2) : MonotoneOn (fun t => angle (halfCot t) t) (Icc (cut k) Θ) := by
  have hs (t : ℝ) (ht : t ∈ Icc (cut k) Θ) : Real.sin t ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi ((cut_bounds k hk).1.trans_le ht.1)
      (by linarith [ht.2,Real.pi_pos])).ne'
  have hd (t : ℝ) (ht : t ∈ Icc (cut k) Θ) := halfCot_angle_derivative t (hs t ht)
  apply monotoneOn_of_deriv_nonneg (convex_Icc (cut k) Θ)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
  intro t ht
  have htt := interior_subset ht
  rw [(hd t htt).deriv]
  have htr : t ∈ Ioo 0 (Real.pi/2) := ⟨(cut_bounds k hk).1.trans_le htt.1,htt.2.trans_lt hΘ⟩
  have hb := halfCot_antitone (cut_bounds k hk) htr htt.1
  rw [halfCot_cut k hk] at hb
  exact (angleDerivative_pos (halfCot t) (halfCot_positive t htr).le (hb.trans hkmax)).le

theorem cut_le_terminal (k ε : ℝ) (hk : 0 < k) (hε : 0 < ε) (hεk : ε ≤ k) :
    cut k ≤ terminalAngle ε := by
  apply Real.arctan_le_arctan_iff.mpr
  exact one_div_le_one_div_of_le hε (by linarith)

theorem taper_angle_monotone (k ε : ℝ) (hk : 0 < k) (hkmax : k ≤ 1/16)
    (hε : 0 < ε) (hεk : ε ≤ k) :
    MonotoneOn (fun t => angle (taperK k ε t) t) (Icc 0 (terminalAngle ε)) := by
  have hc := cut_le_terminal k ε hk hε hεk
  have hm := halfCot_angle_monotone k (terminalAngle ε) hk hkmax (terminalAngle_bounds ε hε).2
  intro x hx y hy hxy
  change angle (taperK k ε x) x ≤ angle (taperK k ε y) y
  rw [taperK_on_interval k ε x hx,taperK_on_interval k ε y hy]
  by_cases hxc : x ≤ cut k
  · rw [if_pos hxc]
    by_cases hyc : y ≤ cut k
    · rw [if_pos hyc]
      unfold angle
      linarith
    · rw [if_neg hyc]
      have hh := hm ⟨le_rfl,hc⟩ ⟨le_of_not_ge hyc,hy.2⟩ (le_of_not_ge hyc)
      change angle (halfCot (cut k)) (cut k) ≤ angle (halfCot y) y at hh
      rw [halfCot_cut k hk] at hh
      have he : angle k x ≤ angle k (cut k) := by unfold angle; linarith
      exact he.trans hh
  · have hyc : ¬y ≤ cut k := by linarith
    rw [if_neg hxc,if_neg hyc]
    exact hm ⟨le_of_not_ge hxc,hx.2⟩ ⟨le_of_not_ge hyc,hy.2⟩ hxy

def taperRadius (k ε t : ℝ) : ℝ :=
  Real.sqrt (1+ε^2)*Real.exp (∫ s in t..terminalAngle ε, taperK k ε s)

theorem taperRadius_positive (k ε t : ℝ) : 0 < taperRadius k ε t :=
  mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _)

theorem taperRadius_derivative (k ε : ℝ) (hk : 0 < k) (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (taperRadius k ε) (-taperK k ε t*taperRadius k ε t) t := by
  have hcont := continuous_taperK k ε hk hε
  have hi := intervalIntegral.integral_hasDerivAt_left
    (hcont.intervalIntegrable t (terminalAngle ε)) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have h := hi.exp.const_mul (Real.sqrt (1+ε^2))
  convert! h using 1
  dsimp [taperRadius]
  ring

def taperProfile (k ε : ℝ) (hk : 0 < k) (hkmax : k ≤ 1/16) (hε : 0 < ε) (hεk : ε ≤ k) :
    Profile (terminalAngle ε) where
  k := taperK k ε
  r := taperRadius k ε
  theta_nonnegative := (terminalAngle_bounds ε hε).1.le
  radius_positive t _ := taperRadius_positive k ε t
  curvature_positive t ht := (taperK_bounds k ε t hk hε ht).1
  radius_derivative t _ := taperRadius_derivative k ε hk hε t
  angle_monotone := taper_angle_monotone k ε hk hkmax hε hεk
  angle_range t ht := by
    have hpos := (taperK_bounds k ε t hk hε ht).1
    have hθ := terminalAngle_bounds ε hε
    have hk0 := Real.arctan_pos.mpr hpos
    have hk1 := Real.arctan_lt_pi_div_two (taperK k ε t)
    dsimp [angle]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem taper_normal_coordinates (k ε t : ℝ) (hk : 0 < k) (hε : 0 < ε)
    (ht : t ∈ Icc 0 (terminalAngle ε)) :
    0 < (normal (taperK k ε t) t) 0 ∧ (normal (taperK k ε t) t) 0 ≤ 1 ∧
    0 ≤ (normal (taperK k ε t) t) 1 := by
  have hb := taperK_bounds k ε t hk hε ht
  have hg := trig_sector ε t hε ht
  change 0 < Real.cos t-taperK k ε t*Real.sin t ∧
    Real.cos t-taperK k ε t*Real.sin t ≤ 1 ∧ 0 ≤ Real.sin t+taperK k ε t*Real.cos t
  exact ⟨by linarith [hb.2.2,hg.2.1],by nlinarith [Real.cos_le_one t,mul_nonneg hb.1.le hg.1],
    add_nonneg hg.1 (mul_nonneg hb.1.le hg.2.1.le)⟩

theorem taperK_zero (k ε : ℝ) (hk : 0 < k) (hε : 0 < ε) : taperK k ε 0=k := by
  rw [taperK_on_interval k ε 0 ⟨le_rfl,(terminalAngle_bounds ε hε).1.le⟩,
    if_pos (cut_bounds k hk).1.le]

theorem taper_terminal_point (k ε : ℝ) (hk : 0 < k) (hkmax : k ≤ 1/16)
    (hε : 0 < ε) (hεk : ε ≤ k) :
    (taperProfile k ε hk hkmax hε hεk).point (terminalAngle ε)=vec ε 1 := by
  change taperRadius k ε (terminalAngle ε) • radial (terminalAngle ε)=vec ε 1
  simp only [taperRadius,intervalIntegral.integral_same,Real.exp_zero,mul_one]
  exact terminal_radial ε hε

end
end SilverAudit.Arc
