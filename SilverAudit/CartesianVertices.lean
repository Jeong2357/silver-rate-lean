-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.MarkedGapLists

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 2400000

def ScheduleTree.vertexPaths : ScheduleTree → Finset (List Bool)
  | .leaf _ => ∅
  | .node left _ right => insert []
      ((left.vertexPaths.image (fun p => false::p)) ∪ (right.vertexPaths.image (fun p => true::p)))

def ScheduleTree.vertexValue : ScheduleTree → List Bool → ℝ
  | .leaf _,_ => 0
  | .node _ q _,[] => q
  | .node left _ _,false::p => left.vertexValue p
  | .node _ _ right,true::p => right.vertexValue p

theorem ScheduleTree.root_mem (left right : ScheduleTree) (q : ℝ) :
    [] ∈ (ScheduleTree.node left q right).vertexPaths := Finset.mem_insert_self _ _

theorem ScheduleTree.left_path_mem (left right : ScheduleTree) (q : ℝ) (p : List Bool) :
    false::p ∈ (ScheduleTree.node left q right).vertexPaths ↔ p ∈ left.vertexPaths := by
  classical
  simp [vertexPaths]

theorem ScheduleTree.right_path_mem (left right : ScheduleTree) (q : ℝ) (p : List Bool) :
    true::p ∈ (ScheduleTree.node left q right).vertexPaths ↔ p ∈ right.vertexPaths := by
  classical
  simp [vertexPaths]

/-- Vertices are actual positive steps of their chronological subtree. -/
theorem ScheduleTree.vertexValue_mem (T : ScheduleTree) (p : List Bool) (hp : p ∈ T.vertexPaths) :
    T.vertexValue p ∈ T.schedule := by
  induction T generalizing p with
  | leaf xs => simp [vertexPaths] at hp
  | node left q right ihL ihR =>
    cases p with
    | nil => exact List.mem_append_right _ (List.mem_cons_self)
    | cons b p =>
      cases b
      · have hp' := (left_path_mem left right q p).mp hp
        exact List.mem_append_left _ (ihL p hp')
      · have hp' := (right_path_mem left right q p).mp hp
        exact List.mem_append_right _ (List.mem_cons_of_mem _ (ihR p hp'))

theorem ScheduleTree.vertexValue_positive_iff (T : ScheduleTree) (hT : T.Cartesian) (p : List Bool) :
    0 < T.vertexValue p ↔ p ∈ T.vertexPaths := by
  induction T generalizing p with
  | leaf xs => simp [vertexValue,vertexPaths]
  | node left q right ihL ihR =>
    cases p with
    | nil => simpa only [vertexValue,root_mem,iff_true] using hT.2.2.1
    | cons b p =>
      cases b
      · simpa only [vertexValue,left_path_mem] using ihL hT.1 p
      · simpa only [vertexValue,right_path_mem] using ihR hT.2.1 p

/-- Exact heap comparison for actual child-subtree vertices. -/
theorem ScheduleTree.child_priority (left right : ScheduleTree) (q : ℝ)
    (hT : (ScheduleTree.node left q right).Cartesian) :
    (∀ p ∈ left.vertexPaths,left.vertexValue p < q) ∧
      (∀ p ∈ right.vertexPaths,right.vertexValue p ≤ q) := by
  constructor
  · intro p hp
    exact hT.2.2.2.1 _ (left.vertexValue_mem p hp)
  · intro p hp
    exact hT.2.2.2.2 _ (right.vertexValue_mem p hp)

end
end SilverAudit.Bands
