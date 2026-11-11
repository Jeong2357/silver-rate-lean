-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.BinaryChildBudget

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 2600000

/-- Original chronological position of a vertex, with offsets determined by
the actual signed lengths of its left intervals. -/
def ScheduleTree.vertexIndex : ScheduleTree → List Bool → ℕ
  | .leaf _,_ => 0
  | .node left _ _,[] => left.schedule.length
  | .node left _ _,false::p => left.vertexIndex p
  | .node left _ right,true::p => left.schedule.length+1+right.vertexIndex p

theorem ScheduleTree.vertexIndex_lt (T : ScheduleTree) (p : List Bool) (hp : p ∈ T.vertexPaths) :
    T.vertexIndex p<T.schedule.length := by
  induction T generalizing p with
  | leaf xs => simp [vertexPaths] at hp
  | node left q right ihL ihR =>
    cases p with
    | nil => simp only [vertexIndex,schedule,List.length_append,List.length_cons]; omega
    | cons b p =>
      cases b
      · have hi := ihL p ((left_path_mem left right q p).mp hp)
        simp only [vertexIndex,schedule,List.length_append,List.length_cons]
        omega
      · have hi := ihR p ((right_path_mem left right q p).mp hp)
        simp only [vertexIndex,schedule,List.length_append,List.length_cons]
        omega

/-- The vertex label is the input step at the proved original index. -/
theorem ScheduleTree.vertexIndex_value (T : ScheduleTree) (p : List Bool) (hp : p ∈ T.vertexPaths) :
    T.schedule[T.vertexIndex p]'(T.vertexIndex_lt p hp)=T.vertexValue p := by
  induction T generalizing p with
  | leaf xs => simp [vertexPaths] at hp
  | node left q right ihL ihR =>
    cases p with
    | nil => simp [vertexIndex,schedule,vertexValue]
    | cons b p =>
      cases b
      · have hp' := (left_path_mem left right q p).mp hp
        have hi := left.vertexIndex_lt p hp'
        simpa only [vertexIndex,schedule,vertexValue,List.getElem_append_left hi] using ihL p hp'
      · have hp' := (right_path_mem left right q p).mp hp
        have hi := right.vertexIndex_lt p hp'
        have hidx : left.schedule.length ≤ left.schedule.length+1+right.vertexIndex p := by omega
        simp only [vertexIndex,schedule,vertexValue,List.getElem_append_right hidx]
        have heq : left.schedule.length+1+right.vertexIndex p-left.schedule.length=right.vertexIndex p+1 := by omega
        simpa only [heq,List.getElem_cons_succ] using ihR p hp'

/-- Distinct actual tree vertices are distinct original chronological steps. -/
theorem ScheduleTree.vertexIndex_injective (T : ScheduleTree) :
    Set.InjOn T.vertexIndex (T.vertexPaths : Set (List Bool)) := by
  intro p hp q hq heq
  induction T generalizing p q with
  | leaf xs => simp [vertexPaths] at hp
  | node left v right ihL ihR =>
    cases p with
    | nil =>
      cases q with
      | nil => rfl
      | cons b q =>
        cases b
        · have hi := left.vertexIndex_lt q ((left_path_mem left right v q).mp hq)
          change left.schedule.length=left.vertexIndex q at heq
          omega
        · change left.schedule.length=left.schedule.length+1+right.vertexIndex q at heq
          omega
    | cons b p =>
      cases q with
      | nil =>
        cases b
        · have hi := left.vertexIndex_lt p ((left_path_mem left right v p).mp hp)
          change left.vertexIndex p=left.schedule.length at heq
          omega
        · change left.schedule.length+1+right.vertexIndex p=left.schedule.length at heq
          omega
      | cons c q =>
        cases b <;> cases c
        · exact congrArg (List.cons false) (ihL ((left_path_mem left right v p).mp hp)
            ((left_path_mem left right v q).mp hq) heq)
        · have hi := left.vertexIndex_lt p ((left_path_mem left right v p).mp hp)
          change left.vertexIndex p=left.schedule.length+1+right.vertexIndex q at heq
          omega
        · have hi := left.vertexIndex_lt q ((left_path_mem left right v q).mp hq)
          change left.schedule.length+1+right.vertexIndex p=left.vertexIndex q at heq
          omega
        · apply congrArg (List.cons true)
          apply ihR ((right_path_mem left right v p).mp hp) ((right_path_mem left right v q).mp hq)
          change left.schedule.length+1+right.vertexIndex p=left.schedule.length+1+right.vertexIndex q at heq
          omega

end
end SilverAudit.Bands
