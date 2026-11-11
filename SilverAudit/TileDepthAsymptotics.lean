-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CompleteTileConstruction

namespace SilverAudit.Tiles
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 5000000

/-- The source's literal depth ceil(3 log_2 log u). -/
def tileDepth (u : ℝ) : ℕ := ⌈3*Real.log (Real.log u)/Real.log 2⌉₊

theorem tileDepth_bounds (u : ℝ) (hu : 1 ≤ Real.log u) :
    3*Real.log (Real.log u)/Real.log 2 ≤ (tileDepth u : ℝ) ∧
      (tileDepth u : ℝ) < 3*Real.log (Real.log u)/Real.log 2+1 := by
  have hx : 0 ≤ 3*Real.log (Real.log u)/Real.log 2 := div_nonneg
    (mul_nonneg (by norm_num) (Real.log_nonneg hu)) (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  exact ⟨Nat.le_ceil _,Nat.ceil_lt_add_one hx⟩

/-- Logarithmic pruning depth is negligible compared with log u. -/
theorem tileDepth_sublog : Tendsto (fun u : ℝ => (tileDepth u : ℝ)/Real.log u) atTop (nhds 0) := by
  have hlog : Tendsto (fun u : ℝ => Real.log (Real.log u)/Real.log u) atTop (nhds 0) := by
    simpa only [pow_one,one_mul,add_zero,Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp Real.tendsto_log_atTop
  have hinv : Tendsto (fun u : ℝ => 1/Real.log u) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hupper : Tendsto (fun u : ℝ => ((3/Real.log 2)*Real.log (Real.log u)+1)/Real.log u) atTop (nhds 0) := by
    have heq : (fun u : ℝ => ((3/Real.log 2)*Real.log (Real.log u)+1)/Real.log u)=
        fun u : ℝ => (3/Real.log 2)*(Real.log (Real.log u)/Real.log u)+1/Real.log u := by funext u; ring
    rw [heq]
    simpa only [mul_zero,add_zero] using (hlog.const_mul (3/Real.log 2)).add hinv
  have hb : ∀ᶠ u : ℝ in atTop,0 ≤ (tileDepth u : ℝ)/Real.log u ∧
      (tileDepth u : ℝ)/Real.log u ≤ ((3/Real.log 2)*Real.log (Real.log u)+1)/Real.log u := by
    filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with u hu
    have hpos : 0<Real.log u := lt_of_lt_of_le (by norm_num) hu
    refine ⟨div_nonneg (Nat.cast_nonneg _) hpos.le,?_⟩
    apply div_le_div_of_nonneg_right _ hpos.le
    have hh := (tileDepth_bounds u hu).2.le
    have heq : 3*Real.log (Real.log u)/Real.log 2=(3/Real.log 2)*Real.log (Real.log u) := by ring
    rwa [heq] at hh
  exact squeeze_zero' (hb.mono (fun _ h => h.1)) (hb.mono (fun _ h => h.2)) hupper

/-- Any fixed exponential loss in the pruning depth is absorbed by every
strictly decaying power of u. This discharges the polylogarithmic losses
in the selected-scale and signed negative-mass estimates. -/
theorem tileDepth_power_decay (A r : ℝ) (hA : 1<A) (hr : 0<r) :
    Tendsto (fun u : ℝ => u^(-r)*A^(tileDepth u)) atTop (nhds 0) := by
  have hA0 : 0<A := lt_trans (by norm_num) hA
  have hlogA : 0<Real.log A := Real.log_pos hA
  have hcoef : 0<r/(2*Real.log A) := div_pos hr (mul_pos (by norm_num) hlogA)
  have hsmall := tileDepth_sublog.eventually_le_const hcoef
  have hbound : ∀ᶠ u : ℝ in atTop,0 ≤ u^(-r)*A^(tileDepth u) ∧ u^(-r)*A^(tileDepth u) ≤ u^(-r/2) := by
    filter_upwards [hsmall,Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),eventually_gt_atTop (0:ℝ)] with u hs hu hu0
    have hlogu : 0<Real.log u := lt_of_lt_of_le (by norm_num) hu
    have hdepth := (div_le_iff₀ hlogu).mp hs
    have hm := mul_le_mul_of_nonneg_right hdepth hlogA.le
    have heq : (r/(2*Real.log A))*Real.log u*Real.log A=(r/2)*Real.log u := by field_simp <;> ring
    rw [heq] at hm
    have hp : A^(tileDepth u) ≤ u^(r/2) := by
      rw [← Real.rpow_natCast,Real.rpow_def_of_pos hA0,Real.rpow_def_of_pos hu0]
      exact Real.exp_le_exp.mpr (by nlinarith only [hm])
    refine ⟨mul_nonneg (Real.rpow_nonneg hu0.le _) (pow_nonneg hA0.le _),?_⟩
    have hh := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hu0.le (-r))
    rw [← Real.rpow_add hu0] at hh
    have hexp : -r+r/2=-r/2 := by ring
    rwa [hexp] at hh
  have hlim : Tendsto (fun u : ℝ => u^(-r/2)) atTop (nhds 0) := by
    simpa only [neg_div] using tendsto_rpow_neg_atTop (show 0<r/2 by linarith)
  exact squeeze_zero' (hbound.mono (fun _ h => h.1)) (hbound.mono (fun _ h => h.2)) hlim

end
end SilverAudit.Tiles
