-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CutNeighborAccounting

namespace SilverAudit.Tiles
open Bands
noncomputable section
set_option maxHeartbeats 6200000

def activeCutPairs (T : ScheduleTree) (θ : ℝ) (keep : CutBlock → CutBlock → Prop) : Finset (CutBlock × CutBlock) := by
  classical
  exact (consecutivePairs (cutBlocks T θ)).toFinset.filter (fun p => keep p.1 p.2)

def activeStartVertices (T : ScheduleTree) (θ : ℝ) (keep : CutBlock → CutBlock → Prop) : Finset (List Bool) :=
  (activeCutPairs T θ keep).image (fun p => p.1.gap)

def activeNextVertices (T : ScheduleTree) (θ : ℝ) (keep : CutBlock → CutBlock → Prop) : Finset (List Bool) :=
  (activeCutPairs T θ keep).image (fun p => p.2.gap)

theorem activeCutPairs_mem (T : ScheduleTree) (θ : ℝ) (keep : CutBlock → CutBlock → Prop)
    (p : CutBlock × CutBlock) (hp : p ∈ activeCutPairs T θ keep) :
    p ∈ consecutivePairs (cutBlocks T θ) ∧ keep p.1 p.2 := by
  classical
  exact ⟨List.mem_toFinset.mp (Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2⟩

theorem active_first_injective (T : ScheduleTree) (θ : ℝ) (keep : CutBlock → CutBlock → Prop) :
    Set.InjOn (fun p : CutBlock × CutBlock => p.1.gap) (↑(activeCutPairs T θ keep) : Set (CutBlock × CutBlock)) := by
  intro p hp q hq heq
  exact List.inj_on_of_nodup_map (cut_neighbor_gap_injectivity T θ).1
    (activeCutPairs_mem T θ keep p hp).1 (activeCutPairs_mem T θ keep q hq).1 heq

theorem active_next_injective (T : ScheduleTree) (θ : ℝ) (keep : CutBlock → CutBlock → Prop) :
    Set.InjOn (fun p : CutBlock × CutBlock => p.2.gap) (↑(activeCutPairs T θ keep) : Set (CutBlock × CutBlock)) := by
  intro p hp q hq heq
  exact List.inj_on_of_nodup_map (cut_neighbor_gap_injectivity T θ).2
    (activeCutPairs_mem T θ keep p hp).1 (activeCutPairs_mem T θ keep q hq).1 heq

theorem active_start_sum (T : ScheduleTree) (θ : ℝ) (keep : CutBlock → CutBlock → Prop) (f : List Bool → ℝ) :
    (∑ v ∈ activeStartVertices T θ keep,f v)=∑ p ∈ activeCutPairs T θ keep,f p.1.gap := by
  classical
  rw [activeStartVertices,Finset.sum_image (active_first_injective T θ keep)]

theorem active_next_sum (T : ScheduleTree) (θ : ℝ) (keep : CutBlock → CutBlock → Prop) (f : List Bool → ℝ) :
    (∑ v ∈ activeNextVertices T θ keep,f v)=∑ p ∈ activeCutPairs T θ keep,f p.2.gap := by
  classical
  rw [activeNextVertices,Finset.sum_image (active_next_injective T θ keep)]

theorem list_sum_toFinset {α : Type*} [DecidableEq α] (xs : List α) (hx : xs.Nodup) (f : α → ℝ) :
    (∑ x ∈ xs.toFinset,f x)=(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hn : x ∉ xs.toFinset := by simpa only [List.mem_toFinset] using (List.nodup_cons.mp hx).1
    rw [List.toFinset_cons,Finset.sum_insert hn,ih hx.of_cons,List.map_cons,List.sum_cons]

theorem active_pair_score_sum (T : ScheduleTree) (θ : ℝ) (keep : CutBlock → CutBlock → Prop)
    (score : CutBlock → CutBlock → ℝ) :
    (∑ p ∈ activeCutPairs T θ keep,max (score p.1 p.2) 0)=
      adjacentPositiveScore keep score (cutBlocks T θ) := by
  classical
  have hn : (consecutivePairs (cutBlocks T θ)).Nodup :=
    List.Nodup.of_map (fun p => p.1.gap) (cut_neighbor_gap_injectivity T θ).1
  rw [activeCutPairs,Finset.sum_filter]
  have hh := list_sum_toFinset (consecutivePairs (cutBlocks T θ)) hn (pairContribution keep score)
  simpa only [pairContribution,adjacentPositiveScore_sum] using hh

theorem visible_active_starts_subset (T : ScheduleTree) (Outer A : Finset (List Bool))
    (u B Λ η L y : ℝ) :
    activeStartVertices T (B+Real.exp y) (VisibleTilePair T Outer A u B Λ η L y) ⊆ A := by
  intro v hv
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
  exact (activeCutPairs_mem T _ _ p hp).2.selected

theorem visible_active_next_subset (T : ScheduleTree) (Outer A : Finset (List Bool))
    (u B Λ η L y : ℝ) :
    activeNextVertices T (B+Real.exp y) (VisibleTilePair T Outer A u B Λ η L y) ⊆ Outer := by
  intro v hv
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
  exact (activeCutPairs_mem T _ _ p hp).2.neighbor

end
end SilverAudit.Tiles
