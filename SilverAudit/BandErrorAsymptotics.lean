-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.BandFinalLemma

namespace SilverAudit.Transport
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 9000000

theorem band_error_log_cube (a c0 c : ℝ) (ha : 0<a) (hc0 : 0<c0) (hc : 0<c) :
    ∀ᶠ u : ℝ in atTop,1 ≤ u ∧ bandFinalError a c0 c u ≤ 4/(Real.log u)^3 := by
  have hlin : Tendsto (fun u : ℝ => Real.log (Real.log u)/Real.log u) atTop (nhds 0) := by
    simpa only [pow_one,one_mul,add_zero,Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp Real.tendsto_log_atTop
  have hsq : Tendsto (fun u : ℝ => (Real.log (Real.log u))^2/Real.log u) atTop (nhds 0) := by
    simpa only [one_mul,add_zero,Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp Real.tendsto_log_atTop
  filter_upwards [hlin.eventually_le_const (show 0<min (c0/3) (a/3) from lt_min (div_pos hc0 (by norm_num)) (div_pos ha (by norm_num))),
    hsq.eventually_le_const (show 0<c/3 from div_pos hc (by norm_num)),Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp 1),
    eventually_ge_atTop (1:ℝ)] with u h1 h2 hloge hu1
  have hu0 : 0<u := by linarith only [hu1]
  have ht : 0<Real.log u := (Real.exp_pos (1:ℝ)).trans_le hloge
  have htt : 0<Real.log (Real.log u) := by
    have hh := Real.log_le_log (Real.exp_pos (1:ℝ)) hloge
    rw [Real.log_exp] at hh
    linarith only [hh]
  have h10 := (div_le_iff₀ ht).mp (h1.trans (min_le_left _ _))
  have h1a := (div_le_iff₀ ht).mp (h1.trans (min_le_right _ _))
  have h2c := (div_le_iff₀ ht).mp h2
  have hlin0 : 3*Real.log (Real.log u) ≤ c0*Real.log u := by nlinarith only [h10]
  have hlina : 3*Real.log (Real.log u) ≤ a*Real.log u := by nlinarith only [h1a]
  have hstretch : 3*Real.log (Real.log u) ≤ c*Real.log u/Real.log (Real.log u) := by
    apply (le_div_iff₀ htt).mpr
    nlinarith only [h2c]
  have hbase : Real.exp (-3*Real.log (Real.log u))=1/(Real.log u)^3 := by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos ht,
      show -3*Real.log (Real.log u)=-(Real.log (Real.log u)*3) by ring,Real.exp_neg,one_div]
    norm_num
  have hp0 : u^(-c0) ≤ 1/(Real.log u)^3 := by
    calc
      _ = Real.exp (-c0*Real.log u) := by rw [Real.rpow_def_of_pos hu0]; congr 1; ring
      _ ≤ Real.exp (-3*Real.log (Real.log u)) := Real.exp_le_exp.mpr (by nlinarith only [hlin0])
      _ = _ := hbase
  have hpa : u^(-a) ≤ 1/(Real.log u)^3 := by
    calc
      _ = Real.exp (-a*Real.log u) := by rw [Real.rpow_def_of_pos hu0]; congr 1; ring
      _ ≤ Real.exp (-3*Real.log (Real.log u)) := Real.exp_le_exp.mpr (by nlinarith only [hlina])
      _ = _ := hbase
  have hpr : stretchedRemainder c u ≤ 1/(Real.log u)^3 := by
    unfold stretchedRemainder
    calc
      _ = Real.exp (-(c*Real.log u/Real.log (Real.log u))) := by congr 1; ring
      _ ≤ Real.exp (-3*Real.log (Real.log u)) := Real.exp_le_exp.mpr (by nlinarith only [neg_le_neg hstretch])
      _ = _ := hbase
  refine ⟨hu1,?_⟩
  unfold bandFinalError
  rw [show 4/(Real.log u)^3=4*(1/(Real.log u)^3) by ring]
  nlinarith only [hp0,hpa,hpr]

end
end SilverAudit.Transport
