-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ConsecutivePairMembership

namespace SilverAudit.Tiles
open Bands SignedIntervals MeasureTheory Set
noncomputable section
set_option maxHeartbeats 7200000

def sourceWindow (T : ScheduleTree) (B : ℝ) (v : List Bool) : Set ℝ :=
  Icc (Real.log (T.vertexValue v-B)+Real.log Silver.rho/4)
    (Real.log (T.vertexValue v-B)+Real.log Silver.rho/2)

def failedVisibleSet (T : ScheduleTree) (Outer A : Finset (List Bool))
    (u B Λ η L : ℝ) (v : List Bool) : Set ℝ :=
  sourceWindow T B v \ visibleStartSet T Outer A u B Λ η L v

theorem sourceWindow_order (T : ScheduleTree) (B : ℝ) (v : List Bool) :
    Real.log (T.vertexValue v-B)+Real.log Silver.rho/4 ≤
      Real.log (T.vertexValue v-B)+Real.log Silver.rho/2 := by linarith [Silver.log_rho_positive]

theorem failedVisibleSet_measurable (T : ScheduleTree) (Outer A : Finset (List Bool))
    (u B Λ η L : ℝ) (v : List Bool) : MeasurableSet (failedVisibleSet T Outer A u B Λ η L v) :=
  measurableSet_Icc.diff (visibleStartSet_measurable T Outer A u B Λ η L v)

theorem failed_half_measure (T : ScheduleTree) (Outer A : Finset (List Bool))
    (u B Λ η L : ℝ) (v : List Bool)
    (hsmall : volume.real (visibleStartSet T Outer A u B Λ η L v)<Real.log Silver.rho/8) :
    Real.log Silver.rho/8 ≤ volume.real (failedVisibleSet T Outer A u B Λ η L v) := by
  have hfinite : volume (sourceWindow T B v) ≠ ⊤ := by
    rw [sourceWindow,Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hdiff := measureReal_sdiff (visibleStartSet_window T Outer A u B Λ η L v)
    (visibleStartSet_measurable T Outer A u B Λ η L v) hfinite
  change volume.real (failedVisibleSet T Outer A u B Λ η L v)=
    volume.real (sourceWindow T B v)-volume.real (visibleStartSet T Outer A u B Λ η L v) at hdiff
  rw [sourceWindow,Real.volume_real_Icc_of_le (sourceWindow_order T B v)] at hdiff
  linarith only [hdiff,hsmall]

theorem source_window_mass_lower (T : ScheduleTree) (B l r : ℝ) (v : List Bool) (E : Set ℝ)
    (hlr : l ≤ r) (hv : B<T.vertexValue v) (hE : MeasurableSet E) (hwindow : E ⊆ sourceWindow T B v)
    (hl : l ≤ Real.log (T.vertexValue v-B)+Real.log Silver.rho/4)
    (hr : Real.log (T.vertexValue v-B)+Real.log Silver.rho/2 ≤ r)
    (hmeasure : Real.log Silver.rho/8 ≤ volume.real E) :
    (Real.log Silver.rho/8)*T.effectiveWeight B v ≤
      ∫ y in l..r,E.indicator (fun y => Real.exp (Silver.nu*y)) y := by
  have hband : E ⊆ Icc l r := fun y hy => ⟨hl.trans (hwindow hy).1,(hwindow hy).2.trans hr⟩
  have hwindowFinite : volume (sourceWindow T B v) ≠ ⊤ := by rw [sourceWindow,Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hfinite := ne_top_of_le_ne_top hwindowFinite (measure_mono hwindow)
  have he : Continuous (fun y : ℝ => Real.exp (Silver.nu*y)) := by fun_prop
  have hei : IntegrableOn (fun y : ℝ => Real.exp (Silver.nu*y)) E volume :=
    he.continuousOn.integrableOn_Icc.mono_set hwindow
  have hci : IntegrableOn (fun _ : ℝ => T.effectiveWeight B v) E volume := integrableOn_const hfinite
  have hlow := setIntegral_mono_on hci hei hE (fun y hy => by
    rw [← T.exp_effectiveWeight B v hv]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ Silver.nu_positive.le
    have hh := (hwindow hy).1
    change Real.log (T.vertexValue v-B)+Real.log Silver.rho/4 ≤ y at hh
    linarith only [hh,Silver.log_rho_positive])
  rw [setIntegral_const,smul_eq_mul] at hlow
  rw [intervalIntegral.integral_of_le hlr,← integral_Icc_eq_integral_Ioc,
    integral_indicator hE,Measure.restrict_restrict hE,inter_eq_left.mpr hband]
  exact (mul_le_mul_of_nonneg_right hmeasure (T.effectiveWeight_nonneg B v)).trans hlow

theorem failed_exposure_weight_lower (T : ScheduleTree) (Outer A : Finset (List Bool))
    (u B Λ η L l r : ℝ) (v : List Bool) (hlr : l ≤ r) (hv : B<T.vertexValue v)
    (hl : l ≤ Real.log (T.vertexValue v-B)+Real.log Silver.rho/4)
    (hr : Real.log (T.vertexValue v-B)+Real.log Silver.rho/2 ≤ r)
    (hsmall : volume.real (visibleStartSet T Outer A u B Λ η L v)<Real.log Silver.rho/8) :
    (Real.log Silver.rho/8)*T.effectiveWeight B v ≤
      ∫ y in l..r,(failedVisibleSet T Outer A u B Λ η L v).indicator (fun y => Real.exp (Silver.nu*y)) y :=
  source_window_mass_lower T B l r v _ hlr hv (failedVisibleSet_measurable T Outer A u B Λ η L v)
    sdiff_subset hl hr (failed_half_measure T Outer A u B Λ η L v hsmall)

theorem failed_exposure_integrable (T : ScheduleTree) (Outer A : Finset (List Bool))
    (u B Λ η L l r : ℝ) (v : List Bool) :
    IntervalIntegrable ((failedVisibleSet T Outer A u B Λ η L v).indicator
      (fun y => Real.exp (Silver.nu*y))) volume l r := by
  have he : IntervalIntegrable (fun y : ℝ => Real.exp (Silver.nu*y)) volume l r :=
    (by fun_prop : Continuous (fun y : ℝ => Real.exp (Silver.nu*y))).intervalIntegrable _ _
  exact ⟨he.1.indicator (failedVisibleSet_measurable T Outer A u B Λ η L v),
    he.2.indicator (failedVisibleSet_measurable T Outer A u B Λ η L v)⟩

end
end SilverAudit.Tiles
