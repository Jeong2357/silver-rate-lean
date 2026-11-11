-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.SplitRefinementGain

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 2800000

/-- Chronological marking of the actual vertices, retaining the original
nonpositive leaf intervals and their signed values. -/
def ScheduleTree.marked (T : ScheduleTree) (keep : List Bool → Bool) (path : List Bool) : List (ℝ × Bool) :=
  match T with
  | .leaf xs => markSteps xs false
  | .node left q right => left.marked keep (path++[false])++(q,keep path)::right.marked keep (path++[true])

theorem ScheduleTree.marked_raw (T : ScheduleTree) (keep : List Bool → Bool) (path : List Bool) :
    (T.marked keep path).map Prod.fst=T.schedule := by
  induction T generalizing path with
  | leaf xs => simp [marked,markSteps,ScheduleTree.schedule,List.map_map,Function.comp_def]
  | node left q right ihL ihR => simp only [marked,List.map_append,List.map_cons,ihL,ihR,ScheduleTree.schedule]

theorem ScheduleTree.marked_length (T : ScheduleTree) (keep : List Bool → Bool) (path : List Bool) :
    (T.marked keep path).length=T.schedule.length := by
  have hh := congrArg List.length (T.marked_raw keep path)
  simpa only [List.length_map] using hh

theorem ScheduleTree.marked_vertex (T : ScheduleTree) (keep : List Bool → Bool) (path p : List Bool)
    (hp : p ∈ T.vertexPaths) :
    (T.marked keep path)[T.vertexIndex p]'(by rw [T.marked_length]; exact T.vertexIndex_lt p hp)=
      (T.vertexValue p,keep (path++p)) := by
  induction T generalizing path p with
  | leaf xs => simp [vertexPaths] at hp
  | node left q right ihL ihR =>
    cases p with
    | nil => simp [marked,vertexIndex,vertexValue,left.marked_length]
    | cons b p =>
      cases b
      · have hp' := (left_path_mem left right q p).mp hp
        have hi : left.vertexIndex p<(left.marked keep (path++[false])).length := by
          rw [left.marked_length]; exact left.vertexIndex_lt p hp'
        simp only [marked,vertexIndex,vertexValue,List.getElem_append_left hi]
        simpa only [List.append_assoc,List.singleton_append] using ihL (path++[false]) p hp'
      · have hp' := (right_path_mem left right q p).mp hp
        have hge : (left.marked keep (path++[false])).length ≤ left.schedule.length+1+right.vertexIndex p := by
          rw [left.marked_length]; omega
        simp only [marked,vertexIndex,vertexValue,List.getElem_append_right hge,left.marked_length]
        have heq : left.schedule.length+1+right.vertexIndex p-left.schedule.length=right.vertexIndex p+1 := by omega
        simpa only [heq,List.getElem_cons_succ,List.append_assoc,List.singleton_append] using ihR (path++[true]) p hp'

/-- An original nonpositive step can never be a selected tree vertex. -/
theorem ScheduleTree.marked_selected_positive (T : ScheduleTree) (hT : T.Cartesian)
    (keep : List Bool → Bool) (path : List Bool) :
    ∀ step ∈ T.marked keep path,step.2=true → 0 < step.1 := by
  induction T generalizing path with
  | leaf xs =>
    intro step hm hb
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    simp at hb
  | node left q right ihL ihR =>
    intro step hm hb
    rcases List.mem_append.mp hm with hm | hm
    · exact ihL hT.1 _ step hm hb
    · rcases List.mem_cons.mp hm with hm | hm
      · cases hm
        exact hT.2.2.1
      · exact ihR hT.2.1 _ step hm hb

end
end SilverAudit.Bands
