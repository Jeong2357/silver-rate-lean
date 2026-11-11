-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CutStateIntegrability

namespace SilverAudit.Tiles
open Bands MeasureTheory Set
noncomputable section
set_option maxHeartbeats 6200000

structure StaticVisiblePair (T : ScheduleTree) (Outer A : Finset (List Bool))
    (u η : ℝ) (s : CutState) (I J : CutBlock) : Prop where
  selected : I.gap ∈ A
  descendants : ∀ b : List Bool,b.length ≤ tileDepth u+2 → I.gap++b ∈ Outer
  neighbor : J.gap ∈ Outer
  neighbor_left : J.gap++[false] ∈ Outer
  neighbor_right : J.gap++[true] ∈ Outer
  noncancelling : ¬T.Cancels J.gap η
  chronological : ∃ before after : List (List Bool),s.1.map CutBlock.gap++[s.2]=before++I.gap::J.gap::after

def stateVisiblePair (T : ScheduleTree) (Outer A : Finset (List Bool))
    (u B η L : ℝ) (s : CutState) (y : ℝ) (I J : CutBlock) : Prop :=
  StaticVisiblePair T Outer A u η s I J ∧ |Real.log (T.vertexValue J.gap-B)-y| ≤ L ∧
    (Real.log (T.vertexValue I.gap-B)+Real.log Silver.rho/4 ≤ y ∧
      y ≤ Real.log (T.vertexValue I.gap-B)+Real.log Silver.rho/2)

theorem stateVisiblePair_measurable (T : ScheduleTree) (Outer A : Finset (List Bool))
    (u B η L : ℝ) (s : CutState) (I J : CutBlock) :
    MeasurableSet {y : ℝ | stateVisiblePair T Outer A u B η L s y I J} := by
  classical
  by_cases hs : StaticVisiblePair T Outer A u η s I J
  · have hv : MeasurableSet {y : ℝ | |Real.log (T.vertexValue J.gap-B)-y| ≤ L} :=
      measurableSet_le (continuous_const.sub continuous_id).abs.measurable measurable_const
    have hl : MeasurableSet {y : ℝ | Real.log (T.vertexValue I.gap-B)+Real.log Silver.rho/4 ≤ y} :=
      measurableSet_le measurable_const measurable_id
    have hr : MeasurableSet {y : ℝ | y ≤ Real.log (T.vertexValue I.gap-B)+Real.log Silver.rho/2} :=
      measurableSet_le measurable_id measurable_const
    simpa only [stateVisiblePair,hs,true_and,Set.setOf_and] using hv.inter (hl.inter hr)
  · simpa only [stateVisiblePair,hs,false_and,Set.setOf_false] using MeasurableSet.empty

theorem stateVisiblePair_iff (T : ScheduleTree) (Outer A : Finset (List Bool))
    (u B Λ η L y : ℝ) (I J : CutBlock) :
    stateVisiblePair T Outer A u B η L (cutState T (B+Real.exp y)) y I J ↔
      VisibleTilePair T Outer A u B Λ η L y I J := by
  constructor
  · rintro ⟨hs,hv,hw⟩
    refine ⟨hs.selected,hs.descendants,hs.neighbor,hs.neighbor_left,hs.neighbor_right,
      hs.noncancelling,?_,hv,hw⟩
    unfold ImmediateFollowing
    rw [← cutBlocks_gap_list]
    exact hs.chronological
  · intro h
    refine ⟨⟨h.selected,h.descendants,h.neighbor,h.neighbor_left,h.neighbor_right,h.noncancelling,?_⟩,
      h.visible,h.window⟩
    have hh := h.chronological
    unfold ImmediateFollowing at hh
    rw [← cutBlocks_gap_list] at hh
    exact hh

theorem weighted_adjacent_score_integrable (keep : ℝ → CutBlock → CutBlock → Prop)
    (hkeep : ∀ I J,MeasurableSet {y : ℝ | keep y I J}) (score : CutBlock → CutBlock → ℝ)
    (Is : List CutBlock) (ν l r : ℝ) :
    IntervalIntegrable (fun y => Real.exp (ν*y)*adjacentPositiveScore (keep y) score Is) volume l r := by
  classical
  induction Is using List.twoStepInduction with
  | nil => simpa only [adjacentPositiveScore,mul_zero] using (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0:ℝ)) volume l r)
  | singleton I => simpa only [adjacentPositiveScore,mul_zero] using (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0:ℝ)) volume l r)
  | cons_cons I J Is ih ihOne =>
    have hf : IntervalIntegrable (fun y : ℝ => Real.exp (ν*y)*max (score I J) 0) volume l r :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const).intervalIntegrable _ _
    have hi : IntervalIntegrable (({y : ℝ | keep y I J}).indicator
        (fun y => Real.exp (ν*y)*max (score I J) 0)) volume l r :=
      ⟨hf.1.indicator (hkeep I J),hf.2.indicator (hkeep I J)⟩
    have hsum := hi.add (ihOne J)
    convert hsum using 1
    ext y
    by_cases hy : keep y I J
    · simp only [adjacentPositiveScore,if_pos hy,Set.indicator,Set.mem_setOf_eq,if_pos hy,Pi.add_apply]
      ring
    · simp only [adjacentPositiveScore,if_neg hy,Set.indicator,Set.mem_setOf_eq,if_neg hy,mul_zero,zero_add,Pi.add_apply]

/-- The literal score integrand is integrable despite its changing
chronological threshold cut and visible-successor selection. -/
theorem visible_pair_score_integrable (T : ScheduleTree) (Outer A : Finset (List Bool))
    (u B Λ η L C cstar l r : ℝ) :
    IntervalIntegrable (fun y => Real.exp (Silver.nu*y)*
      adjacentPositiveScore (VisibleTilePair T Outer A u B Λ η L y) (pairScore T u Λ C cstar)
        (cutBlocks T (B+Real.exp y))) volume l r := by
  classical
  let F : CutState → ℝ → ℝ := fun s y => Real.exp (Silver.nu*y)*
    adjacentPositiveScore (stateVisiblePair T Outer A u B η L s y) (pairScore T u Λ C cstar) s.1
  have hF : ∀ s,IntervalIntegrable (F s) volume l r := by
    intro s
    exact weighted_adjacent_score_integrable _ (stateVisiblePair_measurable T Outer A u B η L s)
      (pairScore T u Λ C cstar) s.1 Silver.nu l r
  have hi := cut_state_interval_integrable T B l r F hF
  convert hi using 1
  ext y
  have heq : (stateVisiblePair T Outer A u B η L (cutState T (B+Real.exp y)) y)=
      VisibleTilePair T Outer A u B Λ η L y := by
    funext I J
    exact propext (stateVisiblePair_iff T Outer A u B Λ η L y I J)
  change Real.exp (Silver.nu*y)*adjacentPositiveScore _ _ _=
    Real.exp (Silver.nu*y)*adjacentPositiveScore
      (stateVisiblePair T Outer A u B η L (cutState T (B+Real.exp y)) y) _ _
  rw [heq]
  rfl

end
end SilverAudit.Tiles
