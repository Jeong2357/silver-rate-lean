-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ArcBoundary
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace SilverAudit.Arc
open Set
noncomputable section
set_option maxHeartbeats 800000

def cut (k : ℝ) : ℝ := terminalAngle (2*k)
def halfCot (t : ℝ) : ℝ := Real.cos t/(2*Real.sin t)
def clampAngle (ε t : ℝ) : ℝ := max 0 (min (terminalAngle ε) t)
def taperK (k ε t : ℝ) : ℝ :=
  if clampAngle ε t ≤ cut k then k else halfCot (clampAngle ε t)

theorem cut_bounds (k : ℝ) (hk : 0 < k) : 0 < cut k ∧ cut k < Real.pi/2 :=
  terminalAngle_bounds (2*k) (by positivity)

theorem clampAngle_bounds (ε t : ℝ) (hε : 0 < ε) : clampAngle ε t ∈ Icc 0 (terminalAngle ε) :=
  ⟨le_max_left _ _,max_le (terminalAngle_bounds ε hε).1.le (min_le_left _ _)⟩

theorem clampAngle_eq (ε t : ℝ) (ht : t ∈ Icc 0 (terminalAngle ε)) : clampAngle ε t=t := by
  rw [clampAngle,min_eq_right ht.2,max_eq_right ht.1]

theorem continuous_clampAngle (ε : ℝ) : Continuous (clampAngle ε) := by unfold clampAngle; fun_prop

theorem halfCot_cut (k : ℝ) (hk : 0 < k) : halfCot (cut k)=k := by
  have h := terminal_sector_boundary (2*k) (by positivity : 0 < 2*k)
  have hs : 0 < Real.sin (cut k) := Real.sin_pos_of_pos_of_lt_pi (cut_bounds k hk).1
    (by linarith [(cut_bounds k hk).2,Real.pi_pos])
  unfold halfCot
  apply (div_eq_iff (mul_ne_zero (by norm_num) hs.ne')).mpr
  change 2*k*Real.sin (cut k)=Real.cos (cut k) at h
  nlinarith

theorem halfCot_positive (t : ℝ) (ht : t ∈ Ioo 0 (Real.pi/2)) : 0 < halfCot t :=
  div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1,Real.pi_pos],ht.2⟩)
    (mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2,Real.pi_pos])))

theorem halfCot_antitone : AntitoneOn halfCot (Ioo (0 : ℝ) (Real.pi/2)) := by
  intro x hx y hy hxy
  have hcx := Real.cos_pos_of_mem_Ioo (show x ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [hx.1,Real.pi_pos],hx.2⟩)
  have hcy := Real.cos_pos_of_mem_Ioo (show y ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [hy.1,Real.pi_pos],hy.2⟩)
  have hsx := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2,Real.pi_pos])
  have hsy := Real.sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2,Real.pi_pos])
  have htan := Real.strictMonoOn_tan.monotoneOn
    (show x ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [hx.1,Real.pi_pos],hx.2⟩)
    (show y ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [hy.1,Real.pi_pos],hy.2⟩) hxy
  rw [Real.tan_eq_sin_div_cos,Real.tan_eq_sin_div_cos,div_le_div_iff₀ hcx hcy] at htan
  apply (div_le_div_iff₀ (mul_pos (by norm_num) hsy) (mul_pos (by norm_num) hsx)).mpr
  nlinarith

theorem continuousAt_halfCot (t : ℝ) (hs : Real.sin t ≠ 0) : ContinuousAt halfCot t := by
  unfold halfCot
  fun_prop (disch := positivity)

theorem halfCot_derivative (t : ℝ) (hs : Real.sin t ≠ 0) :
    HasDerivAt halfCot (-(1+4*(halfCot t)^2)/2) t := by
  have h := (Real.hasDerivAt_cos t).div ((Real.hasDerivAt_sin t).const_mul 2)
    (mul_ne_zero (by norm_num) hs)
  convert! h using 1
  dsimp [halfCot]
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq t]

theorem continuous_taperK (k ε : ℝ) (hk : 0 < k) (hε : 0 < ε) : Continuous (taperK k ε) := by
  unfold taperK
  apply continuous_if_le (continuous_clampAngle ε) continuous_const continuousOn_const
  · intro t ht
    have hb := clampAngle_bounds ε t hε
    have hs : Real.sin (clampAngle ε t) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi ((cut_bounds k hk).1.trans_le ht)
        (by linarith [hb.2,(terminalAngle_bounds ε hε).2,Real.pi_pos])).ne'
    exact ((continuousAt_halfCot _ hs).comp (continuous_clampAngle ε).continuousAt).continuousWithinAt
  · intro t ht
    rw [ht,halfCot_cut k hk]

theorem taperK_on_interval (k ε t : ℝ) (ht : t ∈ Icc 0 (terminalAngle ε)) :
    taperK k ε t=if t ≤ cut k then k else halfCot t := by
  rw [taperK,clampAngle_eq ε t ht]

theorem taperK_bounds (k ε t : ℝ) (hk : 0 < k) (hε : 0 < ε)
    (ht : t ∈ Icc 0 (terminalAngle ε)) :
    0 < taperK k ε t ∧ taperK k ε t ≤ k ∧ taperK k ε t*Real.sin t ≤ Real.cos t/2 := by
  rw [taperK_on_interval k ε t ht]
  have hmax := terminalAngle_bounds ε hε
  have hcos : 0 < Real.cos t := (trig_sector ε t hε ht).2.1
  by_cases htc : t ≤ cut k
  · rw [if_pos htc]
    refine ⟨hk,le_rfl,?_⟩
    by_cases hz : t=0
    · simp [hz]
    · have ht0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hz)
      have hs := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [ht.2,hmax.2,Real.pi_pos])
      have hh := halfCot_antitone ⟨ht0,ht.2.trans_lt hmax.2⟩ (cut_bounds k hk) htc
      rw [halfCot_cut k hk] at hh
      have hm := (le_div_iff₀ (mul_pos (by norm_num) hs)).mp hh
      nlinarith
  · rw [if_neg htc]
    have ht0 : 0 < t := (cut_bounds k hk).1.trans (lt_of_not_ge htc)
    have htt : t ∈ Ioo 0 (Real.pi/2) := ⟨ht0,ht.2.trans_lt hmax.2⟩
    have hs := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [htt.2,Real.pi_pos])
    refine ⟨halfCot_positive t htt,?_,?_⟩
    · have hh := halfCot_antitone (cut_bounds k hk) htt (le_of_not_ge htc)
      simpa only [halfCot_cut k hk] using hh
    · have he : halfCot t*Real.sin t=Real.cos t/2 := by unfold halfCot; field_simp
      exact he.le

theorem taperK_matches_paper (k ε t : ℝ) (hk : 0 < k) (hε : 0 < ε)
    (ht : t ∈ Ioc 0 (terminalAngle ε)) : taperK k ε t=min k (Real.cot t/2) := by
  have hhalf : Real.cot t/2=halfCot t := by rw [Real.cot_eq_cos_div_sin]; unfold halfCot; ring
  rw [hhalf,taperK_on_interval k ε t ⟨ht.1.le,ht.2⟩]
  have htt : t ∈ Ioo 0 (Real.pi/2) := ⟨ht.1,ht.2.trans_lt (terminalAngle_bounds ε hε).2⟩
  split_ifs with h
  · have hh := halfCot_antitone htt (cut_bounds k hk) h
    rw [halfCot_cut k hk] at hh
    exact (min_eq_left hh).symm
  · have hh := halfCot_antitone (cut_bounds k hk) htt (le_of_not_ge h)
    rw [halfCot_cut k hk] at hh
    exact (min_eq_right hh).symm

end
end SilverAudit.Arc
