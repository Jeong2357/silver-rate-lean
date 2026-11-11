-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.BandShallowExtension

namespace SilverAudit.Tiles
open Bands
noncomputable section
set_option maxHeartbeats 5800000

structure CutBlock where
  gap : List Bool
  pivot : List Bool
deriving DecidableEq

def CutBlock.lift (b : Bool) (I : CutBlock) : CutBlock := ⟨b::I.gap,b::I.pivot⟩

/-- Nonterminal threshold-cut gaps and their literal following pivots,
listed in original chronological order. -/
def cutBlocks : ScheduleTree → ℝ → List CutBlock
  | .leaf _,_ => []
  | .node left q right,θ => if θ<q then
      (cutBlocks left θ).map (CutBlock.lift false)++
        ⟨false::rightmostFrontier left θ,[]⟩::(cutBlocks right θ).map (CutBlock.lift true) else []

def CutBlock.steps (T : ScheduleTree) (I : CutBlock) : List ℝ :=
  (T.descend I.gap).schedule++[T.vertexValue I.pivot]

theorem cutBlocks_gap_list (T : ScheduleTree) (θ : ℝ) :
    (cutBlocks T θ).map CutBlock.gap++[rightmostFrontier T θ]=frontierList T θ := by
  induction T with
  | leaf xs => rfl
  | node left q right ihL ihR =>
    by_cases hq : θ<q
    · rw [cutBlocks,if_pos hq,frontierList,if_pos hq,rightmostFrontier,if_pos hq]
      simp only [List.map_append,List.map_cons,List.map_map,CutBlock.lift]
      have hleft := congrArg (List.map (List.cons false)) ihL
      have hright := congrArg (List.map (List.cons true)) ihR
      simp only [List.map_append,List.map_singleton,List.map_map] at hleft hright
      rw [← hleft,← hright]
      simp only [List.append_assoc,List.singleton_append]
      rfl
    · simp only [cutBlocks,frontierList,rightmostFrontier,if_neg hq,List.map_nil,List.nil_append]

theorem cutBlocks_schedule (T : ScheduleTree) (θ : ℝ) :
    (cutBlocks T θ).flatMap (CutBlock.steps T)++(T.descend (rightmostFrontier T θ)).schedule=T.schedule := by
  induction T with
  | leaf xs => rfl
  | node left q right ihL ihR =>
    by_cases hq : θ<q
    · have hleft : ((cutBlocks left θ).map (CutBlock.lift false)).flatMap
          (CutBlock.steps (.node left q right))=(cutBlocks left θ).flatMap (CutBlock.steps left) := by
        rw [List.flatMap_map]
        rfl
      have hright : ((cutBlocks right θ).map (CutBlock.lift true)).flatMap
          (CutBlock.steps (.node left q right))=(cutBlocks right θ).flatMap (CutBlock.steps right) := by
        rw [List.flatMap_map]
        rfl
      rw [cutBlocks,if_pos hq,List.flatMap_append,List.flatMap_cons,hleft,hright,
        rightmostFrontier,if_pos hq]
      change (cutBlocks left θ).flatMap (CutBlock.steps left)++
        (((left.descend (rightmostFrontier left θ)).schedule++[q])++
          (cutBlocks right θ).flatMap (CutBlock.steps right))++
          (right.descend (rightmostFrontier right θ)).schedule=left.schedule++q::right.schedule
      calc
        _ = ((cutBlocks left θ).flatMap (CutBlock.steps left)++(left.descend (rightmostFrontier left θ)).schedule)++
            [q]++((cutBlocks right θ).flatMap (CutBlock.steps right)++(right.descend (rightmostFrontier right θ)).schedule) := by
          simp only [List.append_assoc]
        _ = _ := by rw [ihL,ihR]; simp only [List.append_assoc,List.singleton_append]
    · rw [cutBlocks,if_neg hq,rightmostFrontier,if_neg hq]
      simp only [List.flatMap_nil,List.nil_append,ScheduleTree.descend_nil]

theorem cutBlocks_pivots_above (T : ScheduleTree) (θ : ℝ) :
    ∀ I ∈ cutBlocks T θ,θ<T.vertexValue I.pivot := by
  induction T with
  | leaf xs => simp only [cutBlocks,List.not_mem_nil,false_implies,implies_true]
  | node left q right ihL ihR =>
    intro I hI
    by_cases hq : θ<q
    · rw [cutBlocks,if_pos hq] at hI
      rcases List.mem_append.mp hI with hI | hI
      · obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hI
        exact ihL J hJ
      · rcases List.mem_cons.mp hI with rfl | hI
        · exact hq
        · obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hI
          exact ihR J hJ
    · simp only [cutBlocks,if_neg hq,List.not_mem_nil] at hI

theorem cutBlocks_exterior (T : ScheduleTree) (θ : ℝ) :
    ∀ I ∈ cutBlocks T θ,∃ j : ℕ,I.gap=exteriorLine I.pivot (j+1) := by
  induction T with
  | leaf xs => simp only [cutBlocks,List.not_mem_nil,false_implies,implies_true]
  | node left q right ihL ihR =>
    intro I hI
    by_cases hq : θ<q
    · rw [cutBlocks,if_pos hq] at hI
      rcases List.mem_append.mp hI with hI | hI
      · obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hI
        obtain ⟨j,hj⟩ := ihL J hJ
        refine ⟨j,?_⟩
        simpa only [CutBlock.lift,exteriorLine,List.cons_append] using congrArg (List.cons false) hj
      · rcases List.mem_cons.mp hI with rfl | hI
        · refine ⟨(rightmostFrontier left θ).length,?_⟩
          have hh := (all_right_iff_replicate _).mp (rightmostFrontier_all left θ)
          simpa only [exteriorLine,List.nil_append,List.singleton_append] using congrArg (List.cons false) hh
        · obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp hI
          obtain ⟨j,hj⟩ := ihR J hJ
          refine ⟨j,?_⟩
          simpa only [CutBlock.lift,exteriorLine,List.cons_append] using congrArg (List.cons true) hj
    · simp only [cutBlocks,if_neg hq,List.not_mem_nil] at hI

theorem cutBlocks_following (T : ScheduleTree) (θ : ℝ) (I : CutBlock) (hI : I ∈ cutBlocks T θ) :
    followingExterior I.gap=I.pivot := by
  obtain ⟨j,hj⟩ := cutBlocks_exterior T θ I hI
  exact followingExterior_eq I.gap I.pivot j hj

end
end SilverAudit.Tiles
