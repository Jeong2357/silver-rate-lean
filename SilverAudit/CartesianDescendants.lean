-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CartesianVertices

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 2400000

def ScheduleTree.descend : ScheduleTree → List Bool → ScheduleTree
  | T,[] => T
  | .leaf _,_::_ => .leaf []
  | .node left _ _,false::p => left.descend p
  | .node _ _ right,true::p => right.descend p

theorem ScheduleTree.descend_value (T : ScheduleTree) (p q : List Bool) :
    (T.descend p).vertexValue q=T.vertexValue (p++q) := by
  induction p generalizing T with
  | nil => cases T <;> rfl
  | cons b p ih =>
    cases T with
    | leaf xs => cases q <;> rfl
    | node left v right => cases b <;> exact ih _

theorem ScheduleTree.descend_cartesian (T : ScheduleTree) (hT : T.Cartesian) (p : List Bool) :
    (T.descend p).Cartesian := by
  induction p generalizing T with
  | nil => cases T <;> exact hT
  | cons b p ih =>
    cases T with
    | leaf xs => simp [descend,Cartesian]
    | node left v right =>
      cases b
      · exact ih left hT.1
      · exact ih right hT.2.1

/-- Every actual child has an actual parent, whose positive step is at least
as large; this comparison is derived from the constructed Cartesian tree. -/
theorem ScheduleTree.parent_priority (T : ScheduleTree) (hT : T.Cartesian) (p : List Bool) (b : Bool)
    (hchild : p++[b] ∈ T.vertexPaths) :
    p ∈ T.vertexPaths ∧ T.vertexValue (p++[b]) ≤ T.vertexValue p := by
  let S := T.descend p
  have hS : S.Cartesian := T.descend_cartesian hT p
  have hc := (T.vertexValue_positive_iff hT (p++[b])).mpr hchild
  have hvalue : S.vertexValue [b]=T.vertexValue (p++[b]) := T.descend_value p [b]
  have hroot : S.vertexValue []=T.vertexValue p := by simpa using T.descend_value p []
  rw [← hvalue] at hc
  have hpair : 0 < S.vertexValue [] ∧ S.vertexValue [b] ≤ S.vertexValue [] := by
    cases htree : S with
    | leaf xs => simp [htree,vertexValue] at hc
    | node left q right =>
      rw [htree] at hS
      refine ⟨hS.2.2.1,?_⟩
      cases b
      · have hc' : 0 < left.vertexValue [] := by simpa only [htree,vertexValue] using hc
        have hp := (left.vertexValue_positive_iff hS.1 []).mp hc'
        exact (hS.2.2.2.1 _ (left.vertexValue_mem [] hp)).le
      · have hc' : 0 < right.vertexValue [] := by simpa only [htree,vertexValue] using hc
        have hp := (right.vertexValue_positive_iff hS.2.1 []).mp hc'
        exact hS.2.2.2.2 _ (right.vertexValue_mem [] hp)
  rw [hroot,hvalue] at hpair
  exact ⟨(T.vertexValue_positive_iff hT p).mp hpair.1,hpair.2⟩

end
end SilverAudit.Bands
