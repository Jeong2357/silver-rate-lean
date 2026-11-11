-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CartesianUnique

namespace SilverAudit.Bands
open SignedIntervals
noncomputable section
set_option maxHeartbeats 3200000

def ScheduleTree.positivePart : ScheduleTree → ScheduleTree
  | .leaf xs => .leaf (xs.map (fun q => max q 0))
  | .node left q right => .node left.positivePart (max q 0) right.positivePart

theorem ScheduleTree.positivePart_schedule (T : ScheduleTree) :
    T.positivePart.schedule=T.schedule.map (fun q => max q 0) := by
  induction T with
  | leaf xs => rfl
  | node left q right ihL ihR => simp only [positivePart,schedule,List.map_append,List.map_cons,ihL,ihR]

theorem ScheduleTree.positivePart_cartesian (T : ScheduleTree) (hT : T.Cartesian) : T.positivePart.Cartesian := by
  induction T with
  | leaf xs =>
    intro q hq
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
    exact max_le (hT v hv) le_rfl
  | node left q right ihL ihR =>
    have hq := hT.2.2.1
    refine ⟨ihL hT.1,ihR hT.2.1,hq.trans_le (le_max_left _ _),?_,?_⟩
    · intro v hv
      rw [positivePart_schedule] at hv
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
      exact (max_lt_iff.mpr ⟨hT.2.2.2.1 x hx,hq⟩).trans_le (le_max_left _ _)
    · intro v hv
      rw [positivePart_schedule] at hv
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
      exact (max_le (hT.2.2.2.2 x hx) hq.le).trans (le_max_left _ _)

theorem ScheduleTree.positivePart_vertexPaths (T : ScheduleTree) : T.positivePart.vertexPaths=T.vertexPaths := by
  induction T with
  | leaf xs => rfl
  | node left q right ihL ihR => simp only [positivePart,vertexPaths,ihL,ihR]

theorem ScheduleTree.positivePart_vertexValue (T : ScheduleTree) (p : List Bool) :
    T.positivePart.vertexValue p=max (T.vertexValue p) 0 := by
  induction T generalizing p with
  | leaf xs => simp only [positivePart,vertexValue,max_self]
  | node left q right ihL ihR =>
    cases p with
    | nil => rfl
    | cons b p => cases b <;> first | exact ihL p | exact ihR p

theorem ScheduleTree.positivePart_value_eq (T : ScheduleTree) (hT : T.Cartesian) (p : List Bool) :
    T.positivePart.vertexValue p=T.vertexValue p := by
  rw [positivePart_vertexValue]
  by_cases hp : p ∈ T.vertexPaths
  · exact max_eq_left ((T.vertexValue_positive_iff hT p).mpr hp).le
  · rw [T.vertexValue_eq_zero p hp,max_self]

theorem ScheduleTree.positivePart_weight (T : ScheduleTree) (hT : T.Cartesian) (B : ℝ) (p : List Bool) :
    T.positivePart.effectiveWeight B p=T.effectiveWeight B p := by
  unfold effectiveWeight
  rw [T.positivePart_value_eq hT p]

theorem ScheduleTree.positivePart_effectiveBand (T : ScheduleTree) (hT : T.Cartesian) (B l r : ℝ) :
    T.positivePart.effectiveVertexBand B l r=T.effectiveVertexBand B l r := by
  unfold effectiveVertexBand
  simp only [positivePart_vertexPaths,positivePart_value_eq T hT]

theorem ScheduleTree.positivePart_descend (T : ScheduleTree) (p : List Bool) :
    T.positivePart.descend p=(T.descend p).positivePart := by
  induction p generalizing T with
  | nil => rw [descend_nil,descend_nil]
  | cons b p ih =>
    cases T with
    | leaf xs => rfl
    | node left q right => cases b <;> first | exact ih left | exact ih right

/-- Positive-part replacement produces exactly the source positive-mass
padded interval, at every original Cartesian path. -/
theorem ScheduleTree.positivePart_mass (T : ScheduleTree) (p : List Bool) (B Λ : ℝ) :
    T.positivePart.paddedMass p B Λ=positiveMass (T.descend p).schedule+B+terminalPathPadding p Λ := by
  unfold paddedMass
  rw [positivePart_descend,positivePart_schedule,prefixMax_positive_part]

/-- The positive schedule has the same canonical tree and chronological
vertices, with only each nonpositive leaf interval replaced by zeros. -/
theorem cartesianTree_positive_part (xs : List ℝ) :
    cartesianTree (xs.map (fun q => max q 0))=(cartesianTree xs).positivePart := by
  apply ScheduleTree.cartesian_unique
  · exact cartesianTree_valid _
  · exact (cartesianTree xs).positivePart_cartesian (cartesianTree_valid xs)
  · rw [cartesianTree_schedule,ScheduleTree.positivePart_schedule,cartesianTree_schedule]

end
end SilverAudit.Bands
