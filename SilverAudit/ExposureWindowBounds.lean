-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CutStateMeasurability

namespace SilverAudit.Tiles
open Bands SignedIntervals MeasureTheory Set
noncomputable section
set_option maxHeartbeats 6500000

theorem visibleExposureMass_eq_setIntegral (T : ScheduleTree) (Outer A : Finset (List Bool))
    (u B Λ η L l r : ℝ) (v : List Bool) (hlr : l ≤ r) :
    visibleExposureMass T Outer A u B Λ η L l r v=
      ∫ y in visibleStartSet T Outer A u B Λ η L v ∩ Icc l r,Real.exp (Silver.nu*y) := by
  classical
  have hE := visibleStartSet_measurable T Outer A u B Λ η L v
  have hf : (fun y => Real.exp (Silver.nu*y)*
      (if v ∈ activeStartVertices T (B+Real.exp y) (VisibleTilePair T Outer A u B Λ η L y) then 1 else 0))=
      (visibleStartSet T Outer A u B Λ η L v).indicator (fun y => Real.exp (Silver.nu*y)) := by
    funext y
    by_cases hm : v ∈ activeStartVertices T (B+Real.exp y) (VisibleTilePair T Outer A u B Λ η L y)
    · simp only [if_pos hm,mul_one,Set.indicator,visibleStartSet,Set.mem_setOf_eq,if_pos hm]
    · simp only [if_neg hm,mul_zero,Set.indicator,visibleStartSet,Set.mem_setOf_eq,if_neg hm]
  unfold visibleExposureMass
  rw [hf,intervalIntegral.integral_of_le hlr,← integral_Icc_eq_integral_Ioc,
    integral_indicator hE,Measure.restrict_restrict hE]

theorem visibleExposureMass_upper (T : ScheduleTree) (Outer A : Finset (List Bool))
    (u B Λ η L l r : ℝ) (v : List Bool) (hlr : l ≤ r) (hv : B<T.vertexValue v) :
    visibleExposureMass T Outer A u B Λ η L l r v ≤
      shadowMass Silver.nu (Real.log Silver.rho/4) (Real.log Silver.rho/2)*T.effectiveWeight B v := by
  let yv := Real.log (T.vertexValue v-B)
  let a := yv+Real.log Silver.rho/4
  let b := yv+Real.log Silver.rho/2
  have hab : a ≤ b := by dsimp only [a,b]; linarith [Silver.log_rho_positive]
  have he : Continuous (fun y : ℝ => Real.exp (Silver.nu*y)) := by fun_prop
  have hsub : visibleStartSet T Outer A u B Λ η L v ∩ Icc l r ⊆ Icc a b :=
    fun y hy => visibleStartSet_window T Outer A u B Λ η L v hy.1
  have hm := setIntegral_mono_set (he.continuousOn.integrableOn_Icc :
    IntegrableOn (fun y : ℝ => Real.exp (Silver.nu*y)) (Icc a b) volume)
    (Filter.Eventually.of_forall (fun y => (Real.exp_pos (Silver.nu*y)).le)) hsub.eventuallyLE
  rw [← visibleExposureMass_eq_setIntegral T Outer A u B Λ η L l r v hlr] at hm
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab] at hm
  have hmass := integral_shadow_mass Silver.nu yv (Real.log Silver.rho/4) (Real.log Silver.rho/2) Silver.nu_positive.ne'
  change (∫ y in a..b,Real.exp (Silver.nu*y))=_ at hmass
  rw [hmass,T.exp_effectiveWeight B v hv] at hm
  exact hm

theorem visibleExposureMass_lower (T : ScheduleTree) (Outer A : Finset (List Bool))
    (u B Λ η L l r : ℝ) (v : List Bool) (hlr : l ≤ r) (hv : B<T.vertexValue v)
    (hl : l ≤ Real.log (T.vertexValue v-B)+Real.log Silver.rho/4)
    (hr : Real.log (T.vertexValue v-B)+Real.log Silver.rho/2 ≤ r)
    (hmeasure : Real.log Silver.rho/8 ≤ volume.real (visibleStartSet T Outer A u B Λ η L v)) :
    (Real.log Silver.rho/8)*T.effectiveWeight B v ≤ visibleExposureMass T Outer A u B Λ η L l r v := by
  let E := visibleStartSet T Outer A u B Λ η L v
  let yv := Real.log (T.vertexValue v-B)
  let a := yv+Real.log Silver.rho/4
  let b := yv+Real.log Silver.rho/2
  have hE : MeasurableSet E := visibleStartSet_measurable T Outer A u B Λ η L v
  have hwindow : E ⊆ Icc a b := visibleStartSet_window T Outer A u B Λ η L v
  have hband : E ⊆ Icc l r := fun y hy => ⟨hl.trans (hwindow hy).1,(hwindow hy).2.trans hr⟩
  have hwindowFinite : volume (Icc a b) ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hfinite : volume E ≠ ⊤ := ne_top_of_le_ne_top hwindowFinite (measure_mono hwindow)
  have he : Continuous (fun y : ℝ => Real.exp (Silver.nu*y)) := by fun_prop
  have hei : IntegrableOn (fun y : ℝ => Real.exp (Silver.nu*y)) E volume :=
    he.continuousOn.integrableOn_Icc.mono_set hwindow
  have hci : IntegrableOn (fun _ : ℝ => T.effectiveWeight B v) E volume := integrableOn_const hfinite
  have hlower := setIntegral_mono_on hci hei hE (fun y hy => by
    rw [← T.exp_effectiveWeight B v hv]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ Silver.nu_positive.le
    have hh := (hwindow hy).1
    dsimp only [a,yv] at hh
    linarith only [hh,Silver.log_rho_positive])
  rw [setIntegral_const,smul_eq_mul] at hlower
  have hmass : visibleExposureMass T Outer A u B Λ η L l r v=∫ y in E,Real.exp (Silver.nu*y) := by
    rw [visibleExposureMass_eq_setIntegral T Outer A u B Λ η L l r v hlr,inter_eq_left.mpr hband]
  rw [hmass]
  exact (mul_le_mul_of_nonneg_right hmeasure (T.effectiveWeight_nonneg B v)).trans hlower

end
end SilverAudit.Tiles
