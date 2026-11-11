-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.DescentPowerBudget

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 3800000

theorem ScheduleTree.ancestor_value_le (T : ScheduleTree) (hT : T.Cartesian) (p d : List Bool)
    (hp : p++d ∈ T.vertexPaths) : T.vertexValue (p++d) ≤ T.vertexValue p := by
  have hp0 := T.vertexPaths_prefix p d hp
  have hh := rankedValue_antitone T.schedule.length (fun j => T.schedule[j.val])
    (show (⟨T.vertexRank p,T.vertexRank_lt p hp0⟩ : Fin T.schedule.length) ≤
      ⟨T.vertexRank (p++d),T.vertexRank_lt (p++d) hp⟩ from T.ancestor_rank_le hT p d hp)
  simpa only [T.vertexRank_value hT p hp0,T.vertexRank_value hT (p++d) hp] using hh

/-- Includes child intervals that are leaves and have no positive root. -/
theorem ScheduleTree.frontier_child_of_parent (T : ScheduleTree) (hT : T.Cartesian) (θ : ℝ) (hθ : 0 ≤ θ)
    (p : List Bool) (b : Bool) (hpθ : θ<T.vertexValue p) (hvθ : T.vertexValue (p++[b]) ≤ θ) :
    p++[b] ∈ T.frontierPaths θ := by
  have hp := (T.vertexValue_positive_iff hT p).mp (hθ.trans_lt hpθ)
  induction T generalizing p with
  | leaf xs => simp [ScheduleTree.vertexPaths] at hp
  | node left q right ihL ihR =>
    cases p with
    | nil =>
      change θ<q at hpθ
      rw [ScheduleTree.frontierPaths,if_pos hpθ]
      cases b
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨[],left.frontier_root_mem θ hvθ,rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨[],right.frontier_root_mem θ hvθ,rfl⟩)
    | cons d p =>
      cases d
      · have hp' := (ScheduleTree.left_path_mem left right q p).mp hp
        have hqθ : θ<q := hpθ.trans (hT.2.2.2.1 _ (left.vertexValue_mem p hp'))
        have hfront := ihL hT.1 p hpθ hvθ hp'
        rw [ScheduleTree.frontierPaths,if_pos hqθ]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p++[b],hfront,rfl⟩)
      · have hp' := (ScheduleTree.right_path_mem left right q p).mp hp
        have hqθ : θ<q := hpθ.trans_le (hT.2.2.2.2 _ (right.vertexValue_mem p hp'))
        have hfront := ihR hT.2.1 p hpθ hvθ hp'
        rw [ScheduleTree.frontierPaths,if_pos hqθ]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p++[b],hfront,rfl⟩)

theorem MaxMassDescent.endpoint_frontier {T : ScheduleTree} {B Λ θ S : ℝ} {p d : List Bool}
    (h : MaxMassDescent T B Λ θ S p d) (hT : T.Cartesian) (hθ : 0 ≤ θ)
    (hstart : ∃ a : List Bool,∃ b : Bool,p=a++[b] ∧ θ<T.vertexValue a)
    (hend : T.vertexValue (p++d) ≤ θ) : p++d ∈ T.frontierPaths θ := by
  induction h with
  | stop p hs =>
    obtain ⟨a,b,rfl,ha⟩ := hstart
    simpa only [List.append_nil] using T.frontier_child_of_parent hT θ hθ a b ha (by simpa using hend)
  | step p b d hsel hhalf hmax ht ih =>
    have hend' : T.vertexValue ((p++[b])++d) ≤ θ := by
      simpa only [List.append_assoc,List.singleton_append] using hend
    have hh := ih ⟨p,b,rfl,hsel⟩ hend'
    simpa only [List.append_assoc,List.singleton_append] using hh

/-- The actual frontier interval powers sum to the literal chronological
threshold-cut potential, including terminal and nonpositive leaf intervals. -/
theorem ScheduleTree.frontier_power_sum (T : ScheduleTree) (θ B Λ : ℝ) :
    (∑ p ∈ T.frontierPaths θ,(T.paddedMass p B Λ)^Silver.nu)=
      massPotential (paddedGapMasses (T.thresholdGaps θ) B Λ) := by
  induction T generalizing Λ with
  | leaf xs => simp [ScheduleTree.frontierPaths,ScheduleTree.paddedMass,ScheduleTree.descend,
      ScheduleTree.thresholdGaps,paddedGapMasses,massPotential,terminalPadding,terminalPathPadding,ScheduleTree.schedule]
  | node left q right ihL ihR =>
    by_cases hq : θ<q
    · rw [ScheduleTree.frontierPaths,if_pos hq,ScheduleTree.thresholdGaps,if_pos hq,
        Finset.sum_union (cons_false_true_images_disjoint _ _),
        Finset.sum_image (fun p hp q hq heq => (List.cons.inj heq).2),
        Finset.sum_image (fun p hp q hq heq => (List.cons.inj heq).2),
        paddedGapMasses_append _ _ B Λ (right.thresholdGaps_nonempty θ),
        ← paddedGapMasses_zero,massPotential_append]
      simp only [ScheduleTree.paddedMass_left,ScheduleTree.paddedMass_right]
      rw [ihL,ihR]
    · rw [ScheduleTree.frontierPaths,if_neg hq,ScheduleTree.thresholdGaps,if_neg hq]
      simp only [Finset.sum_singleton,ScheduleTree.paddedMass_root]
      simp [paddedGapMasses,massPotential,ScheduleTree.schedule]

theorem cartesian_frontier_power_eq (xs : List ℝ) (θ B Λ : ℝ) (hθ : 0 ≤ θ) :
    (∑ p ∈ (cartesianTree xs).frontierPaths θ,((cartesianTree xs).paddedMass p B Λ)^Silver.nu)=
      rankPaddedPotential xs.length (fun j => xs[j.val])
        (strictRankCount xs.length (fun j => xs[j.val]) θ) B Λ := by
  rw [ScheduleTree.frontier_power_sum,cartesianTree_rank_cut xs θ hθ]
  rfl

end
end SilverAudit.Bands
