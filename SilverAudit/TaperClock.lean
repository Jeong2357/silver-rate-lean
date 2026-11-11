-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ArcCostLemma

namespace SilverAudit.Arc
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 800000

def turnClock (k ε : ℝ) : ℝ := ∫ t in 0..terminalAngle ε, 1/taperK k ε t

theorem taperK_after_cut (k ε t : ℝ) (hk : 0 < k) (ht : t ∈ Icc (cut k) (terminalAngle ε)) :
    taperK k ε t=halfCot t := by
  have h0 : 0 ≤ t := (cut_bounds k hk).1.le.trans ht.1
  rw [taperK_on_interval k ε t ⟨h0,ht.2⟩]
  by_cases hh : t ≤ cut k
  · have he : t=cut k := le_antisymm hh ht.1
    rw [if_pos hh,he,halfCot_cut k hk]
  · rw [if_neg hh]

theorem reciprocal_taper_after_cut (k ε t : ℝ) (hk : 0 < k) (hε : 0 < ε)
    (ht : t ∈ Icc (cut k) (terminalAngle ε)) : 1/taperK k ε t=2*Real.tan t := by
  have htp : 0 < t := (cut_bounds k hk).1.trans_le ht.1
  have htπ : t < Real.pi/2 := ht.2.trans_lt (terminalAngle_bounds ε hε).2
  have hs : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi htp (by linarith [Real.pi_pos])).ne'
  have hc : Real.cos t ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],htπ⟩).ne'
  rw [taperK_after_cut k ε t hk ht,halfCot,Real.tan_eq_sin_div_cos]
  field_simp

theorem integral_two_tan (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < Real.pi/2) :
    (∫ t in a..b, 2*Real.tan t)=2*Real.log (Real.cos a/Real.cos b) := by
  have hcos (t : ℝ) (ht : t ∈ Icc a b) : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1,Real.pi_pos],ht.2.trans_lt hb⟩
  have hd (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun s => (-2)*Real.log (Real.cos s)) (2*Real.tan t) t := by
    have htt : t ∈ Icc a b := by simpa only [uIcc_of_le hab] using ht
    have h := ((Real.hasDerivAt_cos t).log (hcos t htt).ne').const_mul (-2)
    convert! h using 1
    rw [Real.tan_eq_sin_div_cos]
    ring
  have hint : IntervalIntegrable (fun t => 2*Real.tan t) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro t ht
    have hc := (hcos t ht).ne'
    simp only [Real.tan_eq_sin_div_cos]
    fun_prop (disch := assumption)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  rw [Real.log_div (hcos a ⟨le_rfl,hab⟩).ne' (hcos b ⟨hab,le_rfl⟩).ne']
  linarith

theorem turnClock_formula (k ε : ℝ) (hk : 0 < k) (hε : 0 < ε) (hεk : ε ≤ k) :
    turnClock k ε=cut k/k+2*Real.log (Real.cos (cut k)/Real.cos (terminalAngle ε)) := by
  have hcut := cut_le_terminal k ε hk hε hεk
  have hkc := continuous_taperK k ε hk hε
  have hkp := taperK_positive_all k ε hk hε
  have hc : Continuous (fun t => 1/taperK k ε t) := continuous_const.div hkc (fun t => (hkp t).ne')
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 (cut k)) (hc.intervalIntegrable (μ := volume) (cut k) (terminalAngle ε))
  have hfirst : (∫ t in 0..cut k, 1/taperK k ε t)=cut k/k := by
    calc
      _ = ∫ _t in 0..cut k, 1/k := by
        apply intervalIntegral.integral_congr
        intro t ht
        have htt : t ∈ Icc 0 (cut k) := by simpa only [uIcc_of_le (cut_bounds k hk).1.le] using ht
        change 1/taperK k ε t=1/k
        rw [taperK_on_interval k ε t ⟨htt.1,htt.2.trans hcut⟩,if_pos htt.2]
      _ = _ := by simp [intervalIntegral.integral_const,smul_eq_mul,div_eq_mul_inv]
  have hsecond : (∫ t in cut k..terminalAngle ε, 1/taperK k ε t)=
      2*Real.log (Real.cos (cut k)/Real.cos (terminalAngle ε)) := by
    calc
      _ = ∫ t in cut k..terminalAngle ε, 2*Real.tan t := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact reciprocal_taper_after_cut k ε t hk hε (by simpa only [uIcc_of_le hcut] using ht)
      _ = _ := integral_two_tan _ _ (cut_bounds k hk).1 hcut (terminalAngle_bounds ε hε).2
  rw [hfirst,hsecond] at hsplit
  exact hsplit.symm

theorem terminal_cosine (ε : ℝ) (hε : 0 < ε) :
    Real.cos (terminalAngle ε)=ε/Real.sqrt (1+ε^2) := by
  have h := congrArg (fun v : Plane => v 0) (terminal_radial ε hε)
  change Real.sqrt (1+ε^2)*Real.cos (terminalAngle ε)=ε at h
  apply (eq_div_iff (Real.sqrt_pos.mpr (by positivity : 0 < 1+ε^2)).ne').mpr
  nlinarith

theorem taper_cosine_ratio (k ε : ℝ) (hk : 0 < k) (hkmax : k ≤ 1/16)
    (hε : 0 < ε) (hεk : ε ≤ k) :
    Real.cos (cut k)/Real.cos (terminalAngle ε) ≤ 3*k/ε := by
  have hε1 : ε ≤ 1 := hεk.trans (hkmax.trans (by norm_num))
  have hr : Real.sqrt (1+ε^2) ≤ 3/2 := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1+ε^2),Real.sqrt_nonneg (1+ε^2),
      mul_nonneg hε.le (sub_nonneg.mpr hε1)]
  have hs : 1 ≤ Real.sqrt (1+(2*k)^2) := by
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1+(2*k)^2),Real.sqrt_nonneg (1+(2*k)^2),sq_nonneg (2*k)]
  have hrootpos : 0 < Real.sqrt (1+(2*k)^2) := by positivity
  have hratio : Real.sqrt (1+ε^2)/Real.sqrt (1+(2*k)^2) ≤ 3/2 := by
    apply (div_le_iff₀ hrootpos).mpr
    linarith
  have hh := mul_le_mul_of_nonneg_left hratio
    (show 0 ≤ 2*k/ε from div_nonneg (mul_nonneg (by norm_num) hk.le) hε.le)
  rw [cut,terminal_cosine (2*k) (by positivity),terminal_cosine ε hε]
  calc
    _ = (2*k/ε)*(Real.sqrt (1+ε^2)/Real.sqrt (1+(2*k)^2)) := by field_simp <;> ring
    _ ≤ (2*k/ε)*(3/2) := hh
    _ = _ := by ring

theorem turnClock_upper (k ε : ℝ) (hk : 0 < k) (hkmax : k ≤ 1/16)
    (hε : 0 < ε) (hεk : ε ≤ k) :
    turnClock k ε ≤ Real.pi/(2*k)+2*Real.log (3*k/ε) := by
  rw [turnClock_formula k ε hk hε hεk]
  have hratio := taper_cosine_ratio k ε hk hkmax hε hεk
  have hlog := Real.log_le_log
    (div_pos (Real.cos_arctan_pos _) (Real.cos_arctan_pos _)) hratio
  change Real.log (Real.cos (cut k)/Real.cos (terminalAngle ε)) ≤ Real.log (3*k/ε) at hlog
  have hclock := div_le_div_of_nonneg_right (cut_bounds k hk).2.le hk.le
  have he : (Real.pi/2)/k=Real.pi/(2*k) := by ring
  rw [he] at hclock
  linarith

end
end SilverAudit.Arc
