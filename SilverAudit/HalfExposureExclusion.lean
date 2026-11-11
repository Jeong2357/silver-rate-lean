-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.FailedSuccessorAssignment

namespace SilverAudit.Tiles
open Bands MeasureTheory Set
noncomputable section
set_option maxHeartbeats 7500000

def halfExposureFailures (T : ScheduleTree) (Outer A V : Finset (List Bool))
    (u B Λ η L : ℝ) : Finset (List Bool) := by
  classical
  exact V.filter (fun v => volume.real (visibleStartSet T Outer A u B Λ η L v)<Real.log Silver.rho/8)

/-- Integrating the injective literal-successor assignment charges every
insufficiently exposed start to the bad-gap integral, with the source constant. -/
theorem half_exposure_exclusion_finite (T : ScheduleTree) (Outer A V : Finset (List Bool))
    (u B Λ η L lo hi : ℝ) (hlr : lo ≤ hi)
    (hV : ∀ v ∈ V,StartGeometry T Outer A u B v)
    (hNT : ∀ r ∈ Outer,r.all id=false)
    (heligible : ∀ v ∈ V,B<T.vertexValue v)
    (hwindow : ∀ v ∈ V,lo ≤ Real.log (T.vertexValue v-B)+Real.log Silver.rho/4 ∧
      Real.log (T.vertexValue v-B)+Real.log Silver.rho/2 ≤ hi) :
    (Real.log Silver.rho/8)*(∑ v ∈ halfExposureFailures T Outer A V u B Λ η L,T.effectiveWeight B v) ≤
      ∫ y in lo..hi,Real.exp (Silver.nu*y)*(badSuccessorGaps T Outer B η L y).card := by
  classical
  let F := halfExposureFailures T Outer A V u B Λ η L
  have hsub : F ⊆ V := Finset.filter_subset _ _
  have hint : ∀ v ∈ F,IntervalIntegrable
      ((failedVisibleSet T Outer A u B Λ η L v).indicator (fun y => Real.exp (Silver.nu*y))) volume lo hi :=
    fun v hv => failed_exposure_integrable T Outer A u B Λ η L lo hi v
  have hlower : (Real.log Silver.rho/8)*(∑ v ∈ F,T.effectiveWeight B v) ≤
      ∑ v ∈ F,∫ y in lo..hi,(failedVisibleSet T Outer A u B Λ η L v).indicator
        (fun y => Real.exp (Silver.nu*y)) y := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v hv
    exact failed_exposure_weight_lower T Outer A u B Λ η L lo hi v hlr (heligible v (hsub hv))
      (hwindow v (hsub hv)).1 (hwindow v (hsub hv)).2 (Finset.mem_filter.mp hv).2
  have hupper : (∫ y in lo..hi,∑ v ∈ F,(failedVisibleSet T Outer A u B Λ η L v).indicator
        (fun y => Real.exp (Silver.nu*y)) y) ≤
      ∫ y in lo..hi,Real.exp (Silver.nu*y)*(badSuccessorGaps T Outer B η L y).card := by
    have hsum : IntervalIntegrable (fun y => ∑ v ∈ F,(failedVisibleSet T Outer A u B Λ η L v).indicator
        (fun y => Real.exp (Silver.nu*y)) y) volume lo hi := by
      exact (IntervalIntegrable.sum F hint).congr (fun y hy => by simp only [Finset.sum_apply])
    apply intervalIntegral.integral_mono_on hlr hsum
      (bad_gap_count_integrable T Outer B η L lo hi)
    intro y hy
    have hh := mul_le_mul_of_nonneg_left
      (failed_successor_count_bound T Outer A F u B Λ η L y (fun v hv => hV v (hsub hv)) hNT)
      (Real.exp_pos (Silver.nu*y)).le
    calc
      _ = Real.exp (Silver.nu*y)*(∑ v ∈ F,(failedVisibleSet T Outer A u B Λ η L v).indicator (fun _ => (1:ℝ)) y) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v hv
        by_cases hmem : y ∈ failedVisibleSet T Outer A u B Λ η L v <;> simp [hmem]
      _ ≤ _ := hh
  rw [intervalIntegral.integral_finsetSum hint] at hupper
  exact hlower.trans hupper

end
end SilverAudit.Tiles
