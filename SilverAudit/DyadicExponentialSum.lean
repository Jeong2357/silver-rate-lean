-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.BottomCutPower

namespace SilverAudit.Bands
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 3000000

/-- A finite dyadic family has an exponential error budget depending only
on its smallest scale. No bound on the number of bands is required. -/
theorem dyadic_exp_sum_bound (U a : ℝ) (m : ℕ) (hU : 0<U) (ha : 0<a) :
    (∑ i ∈ Finset.range m,Real.exp (-a*dyadicScale U i)) ≤
      Real.exp (-a*dyadicScale U m)/(1-Real.exp (-a*dyadicScale U m)) := by
  let g := fun i => Real.exp (-a*dyadicScale U i)
  let q := g m
  let S := ∑ i ∈ Finset.range m,g i
  have hq0 : 0<q := Real.exp_pos _
  have hq1 : q<1 := by
    dsimp only [q,g]
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) (dyadicScale_positive U hU m))
  have hrel : ∀ i ∈ Finset.range m,g i ≤ q*g (i+1) := by
    intro i hi
    have hi' : i+1 ≤ m := by have := Finset.mem_range.mp hi; omega
    have hscale := dyadicScale_antitone U hU.le hi'
    have hgi : g (i+1) ≤ q := Real.exp_le_exp.mpr (by nlinarith)
    have hid : g i=g (i+1)*g (i+1) := by
      dsimp only [g]
      rw [← Real.exp_add,dyadicScale_succ]
      congr 1
      ring
    rw [hid]
    exact mul_le_mul_of_nonneg_right hgi (Real.exp_nonneg _)
  have hsum := Finset.sum_le_sum hrel
  rw [← Finset.mul_sum] at hsum
  have hshift : (∑ i ∈ Finset.range m,g (i+1))+g 0=S+q := by
    have h0 := Finset.sum_range_succ' g m
    have h1 := Finset.sum_range_succ g m
    change (∑ i ∈ Finset.range m,g (i+1))+g 0=(∑ i ∈ Finset.range m,g i)+g m
    linarith
  have hg0 : 0 ≤ g 0 := Real.exp_nonneg _
  have hq2 : q*q ≤ q := by nlinarith
  apply (le_div_iff₀ (by linarith : 0<1-q)).mpr
  change S*(1-q) ≤ q
  change S ≤ q*(∑ i ∈ Finset.range m,g (i+1)) at hsum
  nlinarith

def dyadicError (D : CounterexampleRanks) (a : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-a*bandBottomScale D k)/(1-Real.exp (-a*bandBottomScale D k))

theorem dyadicError_zero (D : CounterexampleRanks) (a : ℝ) (ha : 0<a) :
    Tendsto (dyadicError D a) atTop (𝓝 0) := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp ((bandBottomScale_tendsto D).const_mul_atTop ha)
  have he' : Tendsto (fun k => Real.exp (-a*bandBottomScale D k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul] using he
  have hd : Tendsto (fun k => 1-Real.exp (-a*bandBottomScale D k)) atTop (𝓝 ((1:ℝ)-0)) :=
    tendsto_const_nhds.sub he'
  have hquot := he'.div hd (by norm_num : (1:ℝ)-0 ≠ 0)
  change Tendsto (fun k => Real.exp (-a*bandBottomScale D k)/(1-Real.exp (-a*bandBottomScale D k))) atTop (𝓝 0)
  simpa only [sub_zero,zero_div,Pi.div_def] using! hquot

theorem dyadic_exp_sum_bottom_bound (U Y a : ℝ) (m : ℕ)
    (hU : 0<U) (hY : 0<Y) (ha : 0<a) (hYm : Y ≤ dyadicScale U m) :
    (∑ i ∈ Finset.range m,Real.exp (-a*dyadicScale U i)) ≤
      Real.exp (-a*Y)/(1-Real.exp (-a*Y)) := by
  have hle := Real.exp_le_exp.mpr (show -a*dyadicScale U m ≤ -a*Y by nlinarith)
  have heY : Real.exp (-a*Y)<1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hem : Real.exp (-a*dyadicScale U m)<1 := Real.exp_lt_one_iff.mpr (by nlinarith [dyadicScale_positive U hU m])
  refine (dyadic_exp_sum_bound U a m hU ha).trans ?_
  apply (div_le_div_iff₀ (by linarith : 0<1-Real.exp (-a*dyadicScale U m)) (by linarith : 0<1-Real.exp (-a*Y))).mpr
  nlinarith

end
end SilverAudit.Bands
