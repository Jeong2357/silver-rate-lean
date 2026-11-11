-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.LogDepthCompleteTile

namespace SilverAudit.Tiles
open Bands
noncomputable section
set_option maxHeartbeats 5800000

/-- Actual threshold-cut gaps, listed in original chronological order. -/
def frontierList : ScheduleTree → ℝ → List (List Bool)
  | .leaf _,_ => [[]]
  | .node left q right,θ => if θ<q then
      (frontierList left θ).map (List.cons false)++(frontierList right θ).map (List.cons true) else [[]]

def rightmostFrontier : ScheduleTree → ℝ → List Bool
  | .leaf _,_ => []
  | .node _ q right,θ => if θ<q then true::rightmostFrontier right θ else []

theorem frontierList_ne_nil (T : ScheduleTree) (θ : ℝ) : frontierList T θ ≠ [] := by
  induction T with
  | leaf xs => intro heq; cases heq
  | node left q right ihL ihR =>
    by_cases hq : θ<q
    · rw [frontierList,if_pos hq]
      intro heq
      exact ihL (List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp heq).1)
    · rw [frontierList,if_neg hq]
      intro heq
      cases heq

theorem frontierList_toFinset (T : ScheduleTree) (θ : ℝ) : (frontierList T θ).toFinset=T.frontierPaths θ := by
  classical
  have hmap (xs : List (List Bool)) (b : Bool) :
      (xs.map (List.cons b)).toFinset=xs.toFinset.image (List.cons b) := by
    ext v
    simp
  induction T with
  | leaf xs => simp [frontierList,ScheduleTree.frontierPaths]
  | node left q right ihL ihR =>
    by_cases hq : θ<q <;> simp [frontierList,ScheduleTree.frontierPaths,hq,hmap,ihL,ihR]

theorem rightmostFrontier_all (T : ScheduleTree) (θ : ℝ) : (rightmostFrontier T θ).all id=true := by
  induction T with
  | leaf xs => rfl
  | node left q right ihL ihR => by_cases hq : θ<q <;> simp [rightmostFrontier,hq,ihR]

theorem frontierList_last (T : ScheduleTree) (θ : ℝ) : (frontierList T θ).getLast?=some (rightmostFrontier T θ) := by
  induction T with
  | leaf xs => rfl
  | node left q right ihL ihR =>
    by_cases hq : θ<q
    · have hne : (frontierList right θ).map (List.cons true) ≠ [] := by
        simpa only [ne_eq,List.map_eq_nil_iff] using frontierList_ne_nil right θ
      rw [frontierList,if_pos hq,List.getLast?_append_of_ne_nil _ hne,List.getLast?_map,ihR]
      simp only [rightmostFrontier,if_pos hq,Option.map_some]
    · simp only [frontierList,rightmostFrontier,if_neg hq,List.getLast?_singleton]

def FrontierNeighbor (v r : List Bool) : Prop :=
  ∃ (p : List Bool) (j : ℕ) (a : List Bool),v=(p++[false])++List.replicate j true ∧ r=(p++[true])++a

theorem FrontierNeighbor.lift (b : Bool) (v r : List Bool) (hn : FrontierNeighbor v r) :
    FrontierNeighbor (b::v) (b::r) := by
  obtain ⟨p,j,a,hv,hr⟩ := hn
  refine ⟨b::p,j,a,?_,?_⟩
  · simpa only [List.cons_append] using congrArg (List.cons b) hv
  · simpa only [List.cons_append] using congrArg (List.cons b) hr

/-- Consecutive original cut intervals are separated by their literal
following pivot; the next gap lies in that pivot's right subtree. -/
theorem frontierList_neighbors (T : ScheduleTree) (θ : ℝ) : (frontierList T θ).IsChain FrontierNeighbor := by
  induction T with
  | leaf xs => exact List.IsChain.singleton _
  | node left q right ihL ihR =>
    by_cases hq : θ<q
    · rw [frontierList,if_pos hq]
      apply List.IsChain.append
      · apply (List.isChain_map _).mpr
        exact ihL.imp (fun v r hn => FrontierNeighbor.lift false v r hn)
      · apply (List.isChain_map _).mpr
        exact ihR.imp (fun v r hn => FrontierNeighbor.lift true v r hn)
      · intro v hv r hr
        rw [List.getLast?_map,frontierList_last] at hv
        have heq : false::rightmostFrontier left θ=v := by simpa using hv
        obtain ⟨a,ha,har⟩ := List.mem_map.mp (List.mem_of_mem_head? hr)
        subst v
        subst r
        refine ⟨[],(rightmostFrontier left θ).length,a,?_,?_⟩
        · have hall := (all_right_iff_replicate _).mp (rightmostFrontier_all left θ)
          simpa only [List.nil_append,List.singleton_append] using congrArg (List.cons false) hall
        · rfl
    · rw [frontierList,if_neg hq]
      exact List.IsChain.singleton _

def ImmediateFollowing (T : ScheduleTree) (θ : ℝ) (v r : List Bool) : Prop :=
  ∃ before after : List (List Bool),frontierList T θ=before++v::r::after

theorem immediate_frontier_geometry (T : ScheduleTree) (θ : ℝ) (v r : List Bool)
    (hi : ImmediateFollowing T θ v r) : FrontierNeighbor v r := by
  obtain ⟨before,after,heq⟩ := hi
  exact (List.isChain_iff_forall_rel_of_append_cons_cons.mp (frontierList_neighbors T θ)) heq

theorem immediate_frontier_mem (T : ScheduleTree) (θ : ℝ) (v r : List Bool)
    (hi : ImmediateFollowing T θ v r) : v ∈ T.frontierPaths θ ∧ r ∈ T.frontierPaths θ := by
  classical
  obtain ⟨before,after,heq⟩ := hi
  rw [← frontierList_toFinset]
  exact ⟨List.mem_toFinset.mpr (by rw [heq]; simp),List.mem_toFinset.mpr (by rw [heq]; simp)⟩

theorem following_frontier_right (T : ScheduleTree) (θ : ℝ) (v r p : List Bool) (j : ℕ)
    (hv : v=exteriorLine p (j+1)) (hi : ImmediateFollowing T θ v r) :
    ∃ a : List Bool,r=(p++[true])++a := by
  obtain ⟨q,k,a,hvq,hrq⟩ := immediate_frontier_geometry T θ v r hi
  have htq : followingTarget v=some q := by
    rw [hvq]
    simpa only [exteriorLine,List.append_assoc,List.singleton_append] using followingTarget_exteriorLine q k
  have htp : followingTarget v=some p := by rw [hv]; exact followingTarget_exteriorLine p j
  have heq : q=p := Option.some.inj (htq.symm.trans htp)
  exact ⟨a,by rwa [heq] at hrq⟩

theorem frontier_log_visibility (T : ScheduleTree) (hT : T.Cartesian) (v r : List Bool) (B y L : ℝ)
    (hB : 0 ≤ B) (hv : B<T.vertexValue v) (hi : ImmediateFollowing T (B+Real.exp y) v r)
    (hvis : |Real.log (T.vertexValue r-B)-y| ≤ L) :
    Real.log (T.vertexValue v-B)-L ≤ Real.log (T.vertexValue r-B) := by
  have hm := (immediate_frontier_mem T (B+Real.exp y) v r hi).1
  have hh := T.frontier_value_le hT (B+Real.exp y) (add_nonneg hB (Real.exp_pos _).le) v hm
  have hlog := Real.log_le_log (sub_pos.mpr hv) (show T.vertexValue v-B ≤ Real.exp y by linarith only [hh])
  rw [Real.log_exp] at hlog
  linarith only [hlog,(abs_le.mp hvis).1]

end
end SilverAudit.Tiles
