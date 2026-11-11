-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.BadSuccessorGapCover

namespace SilverAudit.Tiles
open Bands MeasureTheory Set
noncomputable section
set_option maxHeartbeats 7000000

theorem suitableGap_measurable (T : ScheduleTree) (Outer : Finset (List Bool))
    (B η ell : ℝ) (v : List Bool) : MeasurableSet {y : ℝ | SuitableGap T Outer B η ell y v} := by
  classical
  have hv : MeasurableSet {y : ℝ | |Real.log (T.vertexValue v-B)-y| ≤ ell} :=
    measurableSet_le (continuous_const.sub continuous_id).abs.measurable measurable_const
  by_cases hs : v ∈ shallowCandidates Outer ∧ ¬T.Cancels v η
  · simpa only [SuitableGap,← and_assoc,hs,not_false_eq_true,true_and] using hv
  · simpa only [SuitableGap,← and_assoc,hs,false_and,Set.setOf_false] using
      (MeasurableSet.empty : MeasurableSet (∅ : Set ℝ))

theorem unsuitableGap_measurable (T : ScheduleTree) (Outer : Finset (List Bool))
    (B η ell : ℝ) (v : List Bool) : MeasurableSet {y : ℝ | ¬SuitableGap T Outer B η ell y v} :=
  (suitableGap_measurable T Outer B η ell v).compl

theorem card_filter_real {α : Type*} [DecidableEq α] (S : Finset α) (p : α → Prop) [DecidablePred p] :
    ((S.filter p).card : ℝ)=∑ v ∈ S,if p v then (1:ℝ) else 0 := by
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]

theorem cutState_frontier_eq (T : ScheduleTree) (θ : ℝ) :
    ((cutState T θ).1.map CutBlock.gap++[(cutState T θ).2]).toFinset=T.frontierPaths θ := by
  change ((cutBlocks T θ).map CutBlock.gap++[rightmostFrontier T θ]).toFinset=T.frontierPaths θ
  rw [cutBlocks_gap_list,frontierList_toFinset]

theorem bad_gap_count_integrable (T : ScheduleTree) (Outer : Finset (List Bool))
    (B η ell l r : ℝ) :
    IntervalIntegrable (fun y => Real.exp (Silver.nu*y)*(badSuccessorGaps T Outer B η ell y).card) volume l r := by
  classical
  let F : CutState → ℝ → ℝ := fun s y => Real.exp (Silver.nu*y)*
    (((s.1.map CutBlock.gap++[s.2]).toFinset.filter (fun v => ¬SuitableGap T Outer B η ell y v)).card : ℝ)
  have hF : ∀ s,IntervalIntegrable (F s) volume l r := by
    intro s
    let V := (s.1.map CutBlock.gap++[s.2]).toFinset
    have hi : ∀ v ∈ V,IntervalIntegrable (fun y => Real.exp (Silver.nu*y)*
        (if ¬SuitableGap T Outer B η ell y v then (1:ℝ) else 0)) volume l r :=
      fun v hv => weighted_constant_indicator_integrable _ (unsuitableGap_measurable T Outer B η ell v) _ _ _ _
    apply (IntervalIntegrable.sum V hi).congr
    intro y hy
    simp only [Finset.sum_apply]
    dsimp only [F]
    rw [card_filter_real,Finset.mul_sum]
  have hi := cut_state_interval_integrable T B l r F hF
  apply hi.congr
  intro y hy
  dsimp only [F]
  rw [cutState_frontier_eq]
  rfl

theorem activeCreatedGaps_card_le (T : ScheduleTree) (P : Finset (List Bool)) (θ : ℝ) :
    ((activeCreatedGaps T P θ).card : ℝ) ≤
      ∑ p ∈ P,∑ b : Bool,if p++[b] ∈ T.frontierPaths θ then (1:ℝ) else 0 := by
  classical
  have hi := Finset.card_image_le
    (s := (P.product (Finset.univ : Finset Bool)).filter (fun q => q.1++[q.2] ∈ T.frontierPaths θ))
    (f := fun q => q.1++[q.2])
  have hr : ((activeCreatedGaps T P θ).card : ℝ) ≤
      (((P.product (Finset.univ : Finset Bool)).filter (fun q => q.1++[q.2] ∈ T.frontierPaths θ)).card : ℝ) := by
    exact_mod_cast hi
  apply hr.trans
  rw [card_filter_real]
  exact le_of_eq (Finset.sum_product P Finset.univ (fun q => if q.1++[q.2] ∈ T.frontierPaths θ then (1:ℝ) else 0))

theorem activeExceptionWindows_card (T : ScheduleTree) (R : Finset (List Bool)) (B ell y : ℝ) :
    ((activeExceptionWindows T R B ell y).card : ℝ)=
      ∑ v ∈ R,(Icc (Real.log (T.vertexValue v-B)) (Real.log (T.vertexValue v-B)+ell)).indicator (fun _ => (1:ℝ)) y := by
  classical
  rw [activeExceptionWindows,card_filter_real]
  apply Finset.sum_congr rfl
  intro v hv
  simp only [Set.indicator]

theorem bad_gap_count_majorant (T : ScheduleTree) (hT : T.Cartesian) (B Λ η l r ell y : ℝ)
    (hB : 0 ≤ B) (hy : y ∈ Icc l r) :
    ((badSuccessorGaps T (T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η) B η ell y).card : ℝ) ≤
      (T.frontierPaths (B+Real.exp r)).card+
      (∑ p ∈ birthExceptions T B Λ η l r ell,∑ b : Bool,
        if p++[b] ∈ T.frontierPaths (B+Real.exp y) then (1:ℝ) else 0)+
      ∑ v ∈ successorExceptions T B Λ η l r ell,
        (Icc (Real.log (T.vertexValue v-B)) (Real.log (T.vertexValue v-B)+ell)).indicator (fun _ => (1:ℝ)) y := by
  have hc := Finset.card_le_card (bad_successor_gap_finset_cover T hT B Λ η l r ell y hB hy)
  have h1 := Finset.card_union_le (T.frontierPaths (B+Real.exp r))
    (activeCreatedGaps T (birthExceptions T B Λ η l r ell) (B+Real.exp y))
  have h2 := Finset.card_union_le
    (T.frontierPaths (B+Real.exp r) ∪ activeCreatedGaps T (birthExceptions T B Λ η l r ell) (B+Real.exp y))
    (activeExceptionWindows T (successorExceptions T B Λ η l r ell) B ell y)
  have hcard : (badSuccessorGaps T (T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η) B η ell y).card ≤
      (T.frontierPaths (B+Real.exp r)).card+
        (activeCreatedGaps T (birthExceptions T B Λ η l r ell) (B+Real.exp y)).card+
        (activeExceptionWindows T (successorExceptions T B Λ η l r ell) B ell y).card := by omega
  have hr : ((badSuccessorGaps T (T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η) B η ell y).card : ℝ) ≤
      (T.frontierPaths (B+Real.exp r)).card+
        (activeCreatedGaps T (birthExceptions T B Λ η l r ell) (B+Real.exp y)).card+
        (activeExceptionWindows T (successorExceptions T B Λ η l r ell) B ell y).card := by exact_mod_cast hcard
  rw [activeExceptionWindows_card] at hr
  linarith only [hr,activeCreatedGaps_card_le T (birthExceptions T B Λ η l r ell) (B+Real.exp y)]

end
end SilverAudit.Tiles
