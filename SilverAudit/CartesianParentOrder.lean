-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CartesianVertexCoverage

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 2800000

/-- Actual parent priorities are strictly earlier in the value/chronological
lexicographic ordering, including equal-valued right children. -/
theorem ScheduleTree.parent_lex_priority (T : ScheduleTree) (hT : T.Cartesian) (p : List Bool) (b : Bool)
    (hc : p++[b] ∈ T.vertexPaths) :
    T.vertexValue (p++[b]) < T.vertexValue p ∨
      T.vertexValue (p++[b])=T.vertexValue p ∧ T.vertexIndex p<T.vertexIndex (p++[b]) := by
  induction T generalizing p with
  | leaf xs => simp [vertexPaths] at hc
  | node left q right ihL ihR =>
    cases p with
    | nil =>
      cases b
      · have hp := (left_path_mem left right q []).mp hc
        exact Or.inl (hT.2.2.2.1 _ (left.vertexValue_mem [] hp))
      · have hp := (right_path_mem left right q []).mp hc
        have hle := hT.2.2.2.2 _ (right.vertexValue_mem [] hp)
        rcases lt_or_eq_of_le hle with hh | hh
        · exact Or.inl hh
        · exact Or.inr ⟨hh,by simp only [List.nil_append,vertexIndex]; omega⟩
    | cons d p =>
      cases d
      · have hp : p++[b] ∈ left.vertexPaths := (left_path_mem left right q (p++[b])).mp hc
        exact ihL hT.1 p hp
      · have hp : p++[b] ∈ right.vertexPaths := (right_path_mem left right q (p++[b])).mp hc
        rcases ihR hT.2.1 p hp with hh | ⟨hh,hi⟩
        · exact Or.inl hh
        · refine Or.inr ⟨hh,?_⟩
          change left.schedule.length+1+right.vertexIndex p<left.schedule.length+1+right.vertexIndex (p++[b])
          omega

end
end SilverAudit.Bands
