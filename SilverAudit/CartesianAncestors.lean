-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CartesianRanks

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 2600000

theorem ScheduleTree.vertexPaths_prefix (T : ScheduleTree) (p q : List Bool)
    (hpq : p++q ∈ T.vertexPaths) : p ∈ T.vertexPaths := by
  induction p generalizing T with
  | nil =>
    cases T with
    | leaf xs => simp [vertexPaths] at hpq
    | node left v right => exact root_mem left right v
  | cons b p ih =>
    cases T with
    | leaf xs => simp [vertexPaths] at hpq
    | node left v right =>
      cases b
      · exact (left_path_mem left right v p).mpr (ih left ((left_path_mem left right v (p++q)).mp hpq))
      · exact (right_path_mem left right v p).mpr (ih right ((right_path_mem left right v (p++q)).mp hpq))

theorem ScheduleTree.ancestor_rank_le (T : ScheduleTree) (hT : T.Cartesian) (p q : List Bool)
    (hpq : p++q ∈ T.vertexPaths) : T.vertexRank p ≤ T.vertexRank (p++q) := by
  induction q generalizing p with
  | nil => simp
  | cons b q ih =>
    have hfull : (p++[b])++q ∈ T.vertexPaths := by simpa only [List.append_assoc,List.singleton_append] using hpq
    have hchild := T.vertexPaths_prefix (p++[b]) q hfull
    have hfirst := T.parent_rank_lt hT p b hchild
    have hrest := ih (p++[b]) hfull
    simpa only [List.append_assoc,List.singleton_append] using hfirst.le.trans hrest

theorem ScheduleTree.ancestor_rank_lt (T : ScheduleTree) (hT : T.Cartesian) (p q : List Bool)
    (hq : q ≠ []) (hpq : p++q ∈ T.vertexPaths) : T.vertexRank p<T.vertexRank (p++q) := by
  obtain ⟨b,q,rfl⟩ := List.exists_cons_of_ne_nil hq
  have hfull : (p++[b])++q ∈ T.vertexPaths := by simpa only [List.append_assoc,List.singleton_append] using hpq
  have hchild := T.vertexPaths_prefix (p++[b]) q hfull
  have hfirst := T.parent_rank_lt hT p b hchild
  have hrest := T.ancestor_rank_le hT (p++[b]) q hfull
  simpa only [List.append_assoc,List.singleton_append] using hfirst.trans_le hrest

/-- Every actual sorted prefix, including an arbitrary chronological tie
prefix, is a pruning of the actual Cartesian tree. -/
theorem ScheduleTree.rankPrefix_ancestor_closed (T : ScheduleTree) (hT : T.Cartesian) (K : ℕ)
    (p q : List Bool) (hpq : p++q ∈ T.vertexPaths) (hselected : T.vertexRank (p++q)<K) :
    p ∈ T.vertexPaths ∧ T.vertexRank p<K :=
  ⟨T.vertexPaths_prefix p q hpq,(T.ancestor_rank_le hT p q hpq).trans_lt hselected⟩

end
end SilverAudit.Bands
