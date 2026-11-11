-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ActualCutParity

namespace SilverAudit.Tiles
open Bands SignedIntervals
noncomputable section
set_option maxHeartbeats 6200000

theorem actualCutCost_leaf (xs : List ℝ) (θ Λ : ℝ) :
    actualCutCost (.leaf xs) θ Λ=ArcCost.phi (prefixMax xs+Λ) := by
  simp only [actualCutCost,blockCutCost,cutBlocks,List.map_nil,List.prod_nil,mul_one,
    rightmostFrontier,ScheduleTree.descend,ScheduleTree.schedule,add_comm Λ]

theorem actualCutCost_node (left right : ScheduleTree) (q θ Λ : ℝ) (hq : θ<q) :
    actualCutCost (.node left q right) θ Λ=
      actualCutCost left θ 0/(q-2)*actualCutCost right θ Λ := by
  have hl : ((cutBlocks left θ).map (CutBlock.lift false)).map (CutBlock.cost (.node left q right))=
      (cutBlocks left θ).map (CutBlock.cost left) := by rw [List.map_map]; rfl
  have hr : ((cutBlocks right θ).map (CutBlock.lift true)).map (CutBlock.cost (.node left q right))=
      (cutBlocks right θ).map (CutBlock.cost right) := by rw [List.map_map]; rfl
  unfold actualCutCost blockCutCost
  rw [cutBlocks,if_pos hq,List.map_append,List.map_cons,hl,hr,List.prod_append,List.prod_cons,
    rightmostFrontier,if_pos hq]
  change ArcCost.phi (Λ+prefixMax (right.descend (rightmostFrontier right θ)).schedule)*
      ((List.map (CutBlock.cost left) (cutBlocks left θ)).prod*
        ((ArcCost.phi (prefixMax (left.descend (rightmostFrontier left θ)).schedule)/(q-2))*
          (List.map (CutBlock.cost right) (cutBlocks right θ)).prod))=_
  simp only [zero_add]
  ring

theorem actualCutCost_node_stop (left right : ScheduleTree) (q θ Λ : ℝ) (hq : ¬θ<q) :
    actualCutCost (.node left q right) θ Λ=ArcCost.phi (prefixMax (ScheduleTree.node left q right).schedule+Λ) := by
  rw [actualCutCost,blockCutCost,cutBlocks,if_neg hq,rightmostFrontier,if_neg hq]
  simp only [List.map_nil,List.prod_nil,mul_one,ScheduleTree.descend_nil,add_comm Λ]

/-- The cost in the constructed parity example is exactly the original
chronological signed phi cut cost, including its terminal parameter. -/
theorem actualCutCost_eq_marked (T : ScheduleTree) (hT : T.Cartesian) (θ Λ : ℝ) (hθ : 0 ≤ θ) :
    actualCutCost T θ Λ=markedCutCost (thresholdMark T.schedule θ) [] Λ := by
  induction T generalizing Λ with
  | leaf xs =>
    rw [actualCutCost_leaf,show (ScheduleTree.leaf xs).schedule=xs from rfl,
      thresholdMark_unselected xs θ (fun q hq => (hT q hq).trans hθ),markedCutCost_unselected]
    rfl
  | node left q right ihL ihR =>
    by_cases hq : θ<q
    · rw [actualCutCost_node left right q θ Λ hq,ihL hT.1 0,ihR hT.2.1 Λ]
      simp only [ScheduleTree.schedule,thresholdMark,List.map_append,List.map_cons,decide_eq_true hq]
      rw [markedCutCost_append_selected]
    · have hqθ : q ≤ θ := le_of_not_gt hq
      have hall : ∀ v ∈ (ScheduleTree.node left q right).schedule,v ≤ θ := by
        intro v hv
        rcases List.mem_append.mp hv with hv | hv
        · exact (hT.2.2.2.1 v hv).le.trans hqθ
        · rcases List.mem_cons.mp hv with hv | hv
          · simpa only [hv] using hqθ
          · exact (hT.2.2.2.2 v hv).trans hqθ
      rw [actualCutCost_node_stop left right q θ Λ hq,thresholdMark_unselected _ θ hall,markedCutCost_unselected]
      rfl

theorem cartesian_actualCutCost (xs : List ℝ) (θ Λ : ℝ) (hθ : 0 ≤ θ) :
    actualCutCost (cartesianTree xs) θ Λ=
      cutPhiCost xs.length (fun i => xs[i.val]) (fun i => decide (θ<xs[i.val])) Λ := by
  rw [actualCutCost_eq_marked _ (cartesianTree_valid _) θ Λ hθ,cartesianTree_schedule]
  have hmark : thresholdMark xs θ=List.ofFn (fun i : Fin xs.length => (xs[i.val],decide (θ<xs[i.val]))) := by
    unfold thresholdMark
    have hh := congrArg (List.map (fun q : ℝ => (q,decide (θ<q)))) (List.ofFn_getElem (xs := xs))
    simpa only [List.map_ofFn,Function.comp_def] using hh.symm
  rw [hmark,markedCutCost_actual]

end
end SilverAudit.Tiles
