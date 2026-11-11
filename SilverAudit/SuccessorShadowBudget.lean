-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.FallbackGainBudget

namespace SilverAudit.Tiles
open Bands SignedIntervals MeasureTheory Set
noncomputable section
set_option maxHeartbeats 6500000

theorem weighted_window_integrable (ν a b c l r : ℝ) :
    IntervalIntegrable (fun y => Real.exp (ν*y)*(Icc a b).indicator (fun _ => c) y) volume l r := by
  have hi : IntervalIntegrable ((Icc a b).indicator (fun _ : ℝ => c)) volume l r :=
    ⟨intervalIntegrable_const.1.indicator measurableSet_Icc,intervalIntegrable_const.2.indicator measurableSet_Icc⟩
  have he : Continuous (fun y : ℝ => Real.exp (ν*y)) := by fun_prop
  exact hi.continuousOn_mul he.continuousOn

theorem weighted_window_integral_le (ν a b c l r : ℝ) (hc : 0 ≤ c) (hab : a ≤ b) (hlr : l ≤ r) :
    (∫ y in l..r,Real.exp (ν*y)*(Icc a b).indicator (fun _ => c) y) ≤
      c*(∫ y in a..b,Real.exp (ν*y)) := by
  have hf : (fun y => Real.exp (ν*y)*(Icc a b).indicator (fun _ => c) y)=
      (Icc a b).indicator (fun y => Real.exp (ν*y)*c) := by
    funext y
    by_cases hy : y ∈ Icc a b <;> simp [hy]
  rw [hf,intervalIntegral.integral_of_le hlr,integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc]
  have he : Continuous (fun y : ℝ => Real.exp (ν*y)*c) := by fun_prop
  have hb := setIntegral_mono_set (he.continuousOn.integrableOn_Icc :
    IntegrableOn (fun y : ℝ => Real.exp (ν*y)*c) (Icc a b) volume)
    (Filter.Eventually.of_forall (fun y => mul_nonneg (Real.exp_pos (ν*y)).le hc))
    (inter_subset_left : Icc a b ∩ Ioc l r ⊆ Icc a b).eventuallyLE
  rw [integral_mul_const,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_mul_const] at hb
  rw [integral_mul_const]
  nlinarith only [hb]

def successorShadow (T : ScheduleTree) (B Λ L y : ℝ) (r : List Bool) : ℝ :=
  (Icc (Real.log (T.vertexValue r-B)-L) (Real.log (T.vertexValue r-B)+L)).indicator
    (fun _ => fallbackGain T Λ r) y

theorem visible_successor_shadow_bound (T : ScheduleTree) (Outer A : Finset (List Bool))
    (u B Λ η L y : ℝ) :
    (∑ r ∈ activeNextVertices T (B+Real.exp y) (VisibleTilePair T Outer A u B Λ η L y),fallbackGain T Λ r) ≤
      ∑ r ∈ shallowCandidates Outer,successorShadow T B Λ L y r := by
  classical
  have hwindow : ∀ r ∈ activeNextVertices T (B+Real.exp y) (VisibleTilePair T Outer A u B Λ η L y),
      y ∈ Icc (Real.log (T.vertexValue r-B)-L) (Real.log (T.vertexValue r-B)+L) := by
    intro r hr
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hr
    have hh := (activeCutPairs_mem T _ _ p hp).2.visible
    exact ⟨by linarith [(abs_le.mp hh).2],by linarith [(abs_le.mp hh).1]⟩
  calc
    _ = ∑ r ∈ activeNextVertices T (B+Real.exp y) (VisibleTilePair T Outer A u B Λ η L y),successorShadow T B Λ L y r := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [successorShadow,Set.indicator_of_mem (hwindow r hr)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (visible_active_next_candidates T Outer A u B Λ η L y)
      (fun r hr hn => by
        unfold successorShadow
        by_cases hy : y ∈ Icc (Real.log (T.vertexValue r-B)-L) (Real.log (T.vertexValue r-B)+L)
        · rw [Set.indicator_of_mem hy]
          unfold fallbackGain
          positivity
        · rw [Set.indicator_of_notMem hy])

theorem successor_shadow_integrable (T : ScheduleTree) (R : Finset (List Bool)) (B Λ L l r : ℝ) :
    IntervalIntegrable (fun y => Real.exp (Silver.nu*y)*∑ v ∈ R,successorShadow T B Λ L y v) volume l r := by
  have hi : ∀ v ∈ R,IntervalIntegrable (fun y => Real.exp (Silver.nu*y)*successorShadow T B Λ L y v) volume l r :=
    fun v hv => weighted_window_integrable _ _ _ _ _ _
  apply (IntervalIntegrable.sum R hi).congr
  intro y hy
  simp only [Finset.sum_apply,Finset.mul_sum]

/-- Successor injectivity and visibility charge the fallback integral to
one finite weighted gain sum, with a fixed exponential-window constant. -/
theorem successor_shadow_integral_bound (T : ScheduleTree) (R : Finset (List Bool)) (B Λ L l r : ℝ)
    (hL : 0 ≤ L) (hlr : l ≤ r) (helig : ∀ v ∈ R,B<T.vertexValue v) :
    (∫ y in l..r,Real.exp (Silver.nu*y)*∑ v ∈ R,successorShadow T B Λ L y v) ≤
      shadowMass Silver.nu (-L) L*(∑ v ∈ R,T.effectiveWeight B v*fallbackGain T Λ v) := by
  classical
  have hpoint (v : List Bool) (hv : v ∈ R) :
      (∫ y in l..r,Real.exp (Silver.nu*y)*successorShadow T B Λ L y v) ≤
      shadowMass Silver.nu (-L) L*(T.effectiveWeight B v*fallbackGain T Λ v) := by
    have hg : 0 ≤ fallbackGain T Λ v := by unfold fallbackGain; positivity
    have hh := weighted_window_integral_le Silver.nu (Real.log (T.vertexValue v-B)-L)
      (Real.log (T.vertexValue v-B)+L) (fallbackGain T Λ v) l r hg (by linarith) hlr
    have hm := integral_shadow_mass Silver.nu (Real.log (T.vertexValue v-B)) (-L) L Silver.nu_positive.ne'
    rw [T.exp_effectiveWeight B v (helig v hv)] at hm
    simp only [← sub_eq_add_neg] at hm
    rw [hm] at hh
    dsimp only [successorShadow]
    nlinarith only [hh]
  have heq : (fun y => Real.exp (Silver.nu*y)*∑ v ∈ R,successorShadow T B Λ L y v)=
      (fun y => ∑ v ∈ R,Real.exp (Silver.nu*y)*successorShadow T B Λ L y v) := by
    funext y
    rw [Finset.mul_sum]
  have hi : ∀ v ∈ R,IntervalIntegrable (fun y => Real.exp (Silver.nu*y)*successorShadow T B Λ L y v) volume l r :=
    fun v hv => weighted_window_integrable _ _ _ _ _ _
  rw [heq,intervalIntegral.integral_finsetSum hi,Finset.mul_sum]
  exact Finset.sum_le_sum hpoint

end
end SilverAudit.Tiles
