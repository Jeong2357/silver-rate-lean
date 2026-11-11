-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CartesianRankMarking

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 3000000

def AncestorClosedMark (T : ScheduleTree) (keep : List Bool → Bool) (path : List Bool) : Prop :=
  ∀ p q : List Bool,p++q ∈ T.vertexPaths → keep (path++(p++q))=true → keep (path++p)=true

theorem AncestorClosedMark.left {left right : ScheduleTree} {v : ℝ}
    {keep : List Bool → Bool} {path : List Bool} (hc : AncestorClosedMark (.node left v right) keep path) :
    AncestorClosedMark left keep (path++[false]) := by
  intro p q hpq hs
  have hmem : (false::p)++q ∈ (ScheduleTree.node left v right).vertexPaths :=
    (ScheduleTree.left_path_mem left right v (p++q)).mpr hpq
  have hh := hc (false::p) q hmem (by
    simpa only [List.append_assoc,List.cons_append,List.singleton_append,List.nil_append] using hs)
  simpa only [List.append_assoc,List.cons_append,List.singleton_append,List.nil_append] using hh

theorem AncestorClosedMark.right {left right : ScheduleTree} {v : ℝ}
    {keep : List Bool → Bool} {path : List Bool} (hc : AncestorClosedMark (.node left v right) keep path) :
    AncestorClosedMark right keep (path++[true]) := by
  intro p q hpq hs
  have hmem : (true::p)++q ∈ (ScheduleTree.node left v right).vertexPaths :=
    (ScheduleTree.right_path_mem left right v (p++q)).mpr hpq
  have hh := hc (true::p) q hmem (by
    simpa only [List.append_assoc,List.cons_append,List.singleton_append,List.nil_append] using hs)
  simpa only [List.append_assoc,List.cons_append,List.singleton_append,List.nil_append] using hh

theorem ScheduleTree.marked_unselected (T : ScheduleTree) (keep : List Bool → Bool) (path : List Bool)
    (hkeep : ∀ p ∈ T.vertexPaths,keep (path++p)=false) :
    T.marked keep path=markSteps T.schedule false := by
  induction T generalizing path with
  | leaf xs => rfl
  | node left q right ihL ihR =>
    have hroot : keep path=false := by simpa using hkeep [] (root_mem left right q)
    have hleft : ∀ p ∈ left.vertexPaths,keep ((path++[false])++p)=false := by
      intro p hp
      have hh := hkeep (false::p) ((left_path_mem left right q p).mpr hp)
      simpa only [List.append_assoc,List.singleton_append] using hh
    have hright : ∀ p ∈ right.vertexPaths,keep ((path++[true])++p)=false := by
      intro p hp
      have hh := hkeep (true::p) ((right_path_mem left right q p).mpr hp)
      simpa only [List.append_assoc,List.singleton_append] using hh
    rw [marked,ihL _ hleft,ihR _ hright,hroot]
    simp only [markSteps,schedule,List.map_append,List.map_cons]

def ScheduleTree.pruningGaps (T : ScheduleTree) (keep : List Bool → Bool) (path : List Bool) : List (List ℝ) :=
  match T with
  | .leaf xs => [xs]
  | .node left q right => if keep path then
      left.pruningGaps keep (path++[false])++right.pruningGaps keep (path++[true]) else [T.schedule]

/-- Every ancestor-closed vertex marking has exactly its literal chronological
pruning gaps, including the arbitrary chronological tie-prefix case. -/
theorem ScheduleTree.pruningGaps_eq_marked (T : ScheduleTree) (keep : List Bool → Bool) (path : List Bool)
    (hc : AncestorClosedMark T keep path) :
    T.pruningGaps keep path=markedGapLists (T.marked keep path) [] := by
  induction T generalizing path with
  | leaf xs =>
    rw [marked,markedGapLists_unselected]
    rfl
  | node left q right ihL ihR =>
    by_cases hroot : keep path=true
    · rw [pruningGaps,if_pos hroot,ihL _ hc.left,ihR _ hc.right,marked,hroot,markedGapLists_append_selected]
    · have hfalse : keep path=false := Bool.eq_false_of_not_eq_true hroot
      have hnone : ∀ p ∈ (ScheduleTree.node left q right).vertexPaths,keep (path++p)=false := by
        intro p hp
        apply Bool.eq_false_of_not_eq_true
        intro hs
        have hh := hc [] p hp (by simpa using hs)
        exact hroot (by simpa using hh)
      rw [pruningGaps,if_neg hroot,(ScheduleTree.node left q right).marked_unselected keep path hnone,
        markedGapLists_unselected]
      simp only [List.nil_append]

theorem ScheduleTree.rankPrefix_mark_closed (T : ScheduleTree) (hT : T.Cartesian) (K : ℕ) :
    AncestorClosedMark T (fun p => decide (T.vertexRank p<K)) [] := by
  intro p q hpq hs
  have hsel : T.vertexRank (p++q)<K := by simpa using hs
  have hp := T.rankPrefix_ancestor_closed hT K p q hpq hsel
  simpa using hp.2

/-- The exact gap-list identity for every actual sorted prefix with positive
selected values, including its partial chronological ties. -/
theorem ScheduleTree.pruningGaps_rank_prefix (T : ScheduleTree) (hT : T.Cartesian) (K : ℕ)
    (hbig : ∀ i : Fin T.schedule.length,i.val<K →
      0 < rankedValue T.schedule.length (fun j => T.schedule[j.val]) i) :
    T.pruningGaps (fun p => decide (T.vertexRank p<K)) []=
      Capacity.cutGapLists T.schedule.length (fun i => T.schedule[i.val])
        (rankMask T.schedule.length (fun i => T.schedule[i.val]) K) [] := by
  rw [T.pruningGaps_eq_marked _ [] (T.rankPrefix_mark_closed hT K),T.marked_rank_prefix hT K hbig]
  exact markedGapLists_ofFn _ _ _ []

end
end SilverAudit.Bands
