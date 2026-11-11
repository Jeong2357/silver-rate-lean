-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.BandCutPairIntegral

namespace SilverAudit.Tiles
open Bands
noncomputable section
set_option maxHeartbeats 6200000

theorem frontierList_nodup (T : ScheduleTree) (θ : ℝ) : (frontierList T θ).Nodup := by
  induction T with
  | leaf xs => simp only [frontierList,List.nodup_cons,List.not_mem_nil,List.nodup_nil,not_false_eq_true,and_self]
  | node left q right ihL ihR =>
    by_cases hq : θ<q
    · rw [frontierList,if_pos hq]
      have hln : ((frontierList left θ).map (List.cons false)).Nodup :=
        ihL.map (fun a b hab => (List.cons.inj hab).2)
      have hrn : ((frontierList right θ).map (List.cons true)).Nodup :=
        ihR.map (fun a b hab => (List.cons.inj hab).2)
      apply hln.append hrn
      apply List.disjoint_left.mpr
      intro a ha hb
      obtain ⟨v,hv,heq⟩ := List.mem_map.mp ha
      obtain ⟨w,hw,heq'⟩ := List.mem_map.mp hb
      have hh := (List.cons.inj (heq.trans heq'.symm)).1
      cases hh
    · simp only [frontierList,if_neg hq,List.nodup_cons,List.not_mem_nil,List.nodup_nil,not_false_eq_true,and_self]

theorem cutBlocks_gaps_nodup (T : ScheduleTree) (θ : ℝ) : ((cutBlocks T θ).map CutBlock.gap).Nodup := by
  have hh := frontierList_nodup T θ
  rw [← cutBlocks_gap_list] at hh
  exact hh.of_append_left

def consecutivePairs {α : Type*} : List α → List (α × α)
  | [] => []
  | [_] => []
  | I::J::rest => (I,J)::consecutivePairs (J::rest)

theorem consecutivePairs_members {α : Type*} (Is : List α) (p : α × α) (hp : p ∈ consecutivePairs Is) :
    p.1 ∈ Is ∧ p.2 ∈ Is.tail := by
  induction Is using List.twoStepInduction with
  | nil => simp only [consecutivePairs,List.not_mem_nil] at hp
  | singleton I => simp only [consecutivePairs,List.not_mem_nil] at hp
  | cons_cons I J Is ih ihOne =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨List.mem_cons_self,List.mem_cons_self⟩
    · obtain ⟨hl,hr⟩ := ihOne J hp
      exact ⟨List.mem_cons_of_mem I hl,List.mem_cons_of_mem J hr⟩

theorem consecutivePairs_left_nodup {α β : Type*} (f : α → β) (Is : List α) (hn : (Is.map f).Nodup) :
    ((consecutivePairs Is).map (fun p => f p.1)).Nodup := by
  induction Is using List.twoStepInduction with
  | nil => exact List.nodup_nil
  | singleton I => exact List.nodup_nil
  | cons_cons I J Is ih ihOne =>
    have htail := hn.of_cons
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      obtain ⟨p,hp,heq⟩ := List.mem_map.mp hm
      have hleft := (consecutivePairs_members (J::Is) p hp).1
      exact (List.nodup_cons.mp hn).1 (List.mem_map.mpr ⟨p.1,hleft,heq⟩)
    · exact ihOne J htail

theorem consecutivePairs_right_nodup {α β : Type*} (f : α → β) (Is : List α) (hn : (Is.map f).Nodup) :
    ((consecutivePairs Is).map (fun p => f p.2)).Nodup := by
  induction Is using List.twoStepInduction with
  | nil => exact List.nodup_nil
  | singleton I => exact List.nodup_nil
  | cons_cons I J Is ih ihOne =>
    have htail := hn.of_cons
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      obtain ⟨p,hp,heq⟩ := List.mem_map.mp hm
      have hright := (consecutivePairs_members (J::Is) p hp).2
      exact (List.nodup_cons.mp htail).1 (List.mem_map.mpr ⟨p.2,hright,heq⟩)
    · exact ihOne J htail

def pairContribution (keep : CutBlock → CutBlock → Prop) (score : CutBlock → CutBlock → ℝ)
    (p : CutBlock × CutBlock) : ℝ := by
  classical
  exact if keep p.1 p.2 then max (score p.1 p.2) 0 else 0

theorem adjacentPositiveScore_sum (keep : CutBlock → CutBlock → Prop) (score : CutBlock → CutBlock → ℝ)
    (Is : List CutBlock) : adjacentPositiveScore keep score Is=
      ((consecutivePairs Is).map (pairContribution keep score)).sum := by
  classical
  induction Is using List.twoStepInduction with
  | nil => rfl
  | singleton I => rfl
  | cons_cons I J Is ih ihOne =>
    simp only [adjacentPositiveScore,consecutivePairs,List.map_cons,List.sum_cons,ihOne J,pairContribution]

/-- Both maps, from a chronological pair to its first gap and to its
successor gap, are injective on the actual finite cut pairs. -/
theorem cut_neighbor_gap_injectivity (T : ScheduleTree) (θ : ℝ) :
    ((consecutivePairs (cutBlocks T θ)).map (fun p => p.1.gap)).Nodup ∧
    ((consecutivePairs (cutBlocks T θ)).map (fun p => p.2.gap)).Nodup :=
  ⟨consecutivePairs_left_nodup CutBlock.gap _ (cutBlocks_gaps_nodup T θ),
    consecutivePairs_right_nodup CutBlock.gap _ (cutBlocks_gaps_nodup T θ)⟩

end
end SilverAudit.Tiles
