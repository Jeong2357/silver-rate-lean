-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.DyadicScales
import Mathlib.MeasureTheory.Integral.Average

namespace SilverAudit.Bands
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 3000000

/-- Choose an actual interval point below the mean while avoiding any finite
set of step thresholds. No continuity or attainment of a minimum is assumed. -/
theorem interval_mean_choice (f : ℝ → ℝ) (a b C : ℝ) (critical : Finset ℝ)
    (hab : a<b) (hf : IntervalIntegrable f volume a b) (hbudget : (∫ y in a..b,f y) ≤ C) :
    ∃ y ∈ Ioc a b,y ∉ critical ∧ f y ≤ C/(b-a) := by
  classical
  let μ := volume.restrict (Ioc a b)
  have hvol : μ univ=ENNReal.ofReal (b-a) := by simp only [μ,Measure.restrict_apply_univ,Real.volume_Ioc]
  letI : IsFiniteMeasure μ := ⟨by rw [hvol]; exact ENNReal.ofReal_lt_top⟩
  have hμ : μ ≠ 0 := by
    intro hz
    have hh := congrArg (fun ν : Measure ℝ => ν univ) hz
    simp only [hvol,Measure.coe_zero,Pi.zero_apply] at hh
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hh
  let N : Set ℝ := (critical : Set ℝ)∪(Ioc a b)ᶜ
  have hN : μ N=0 := by
    apply measure_union_null_iff.mpr
    refine ⟨critical.measure_zero μ,?_⟩
    dsimp [μ]
    rw [Measure.restrict_apply measurableSet_Ioc.compl,compl_inter_self,measure_empty]
  have hfi : Integrable f μ := hf.1
  obtain ⟨y,hy,hmean⟩ := exists_notMem_null_le_average hμ hfi hN
  have hgood : y ∉ critical ∧ y ∈ Ioc a b := by
    have hh := not_or.mp hy
    exact ⟨hh.1,by simpa only [mem_compl_iff,not_not] using hh.2⟩
  have havg : (⨍ y,f y ∂μ)=(∫ y in a..b,f y)/(b-a) := by
    rw [average_eq]
    change ((μ univ).toReal)⁻¹*(∫ y,f y ∂μ)=(∫ y in a..b,f y)/(b-a)
    rw [hvol,ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le),intervalIntegral.integral_of_le hab.le]
    dsimp only [μ]
    ring
  rw [havg] at hmean
  exact ⟨y,hgood.2,hgood.1,hmean.trans (div_le_div_of_nonneg_right hbudget (sub_nonneg.mpr hab.le))⟩

end
end SilverAudit.Bands
