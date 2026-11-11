-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CartesianAncestors

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 2600000

theorem ScheduleTree.vertexValue_eq_zero (T : ScheduleTree) (p : List Bool) (hp : p ∉ T.vertexPaths) :
    T.vertexValue p=0 := by
  induction T generalizing p with
  | leaf xs => rfl
  | node left q right ihL ihR =>
    cases p with
    | nil => exact False.elim (hp (root_mem left right q))
    | cons b p =>
      cases b
      · exact ihL p (fun hh => hp ((left_path_mem left right q p).mpr hh))
      · exact ihR p (fun hh => hp ((right_path_mem left right q p).mpr hh))

def ScheduleTree.effectiveWeight (T : ScheduleTree) (B : ℝ) (p : List Bool) : ℝ :=
  (max (T.vertexValue p-B) 0)^Silver.nu

theorem ScheduleTree.effectiveWeight_nonneg (T : ScheduleTree) (B : ℝ) (p : List Bool) :
    0 ≤ T.effectiveWeight B p := Real.rpow_nonneg (le_max_right _ _) _

theorem ScheduleTree.effectiveWeight_zero (T : ScheduleTree) (B : ℝ) (hB : 0 ≤ B) (p : List Bool)
    (hp : p ∉ T.vertexPaths) : T.effectiveWeight B p=0 := by
  unfold effectiveWeight
  rw [T.vertexValue_eq_zero p hp,max_eq_right (by linarith)]
  exact Real.zero_rpow Silver.nu_positive.ne'

theorem ScheduleTree.child_weight_le (T : ScheduleTree) (hT : T.Cartesian) (B : ℝ) (hB : 0 ≤ B)
    (p : List Bool) (b : Bool) : T.effectiveWeight B (p++[b]) ≤ T.effectiveWeight B p := by
  by_cases hc : p++[b] ∈ T.vertexPaths
  · have hp := T.parent_priority hT p b hc
    apply Real.rpow_le_rpow (le_max_right _ _) _ Silver.nu_positive.le
    exact max_le_max (sub_le_sub_right hp.2 B) le_rfl
  · rw [T.effectiveWeight_zero B hB (p++[b]) hc]
    exact T.effectiveWeight_nonneg B p

/-- The abstract binary charging inequality instantiated with actual effective
weights of the actual Cartesian tree. -/
theorem ScheduleTree.children_weight_budget (T : ScheduleTree) (hT : T.Cartesian) (B : ℝ) (hB : 0 ≤ B)
    (children parents : Finset (List Bool))
    (hparents : ∀ v ∈ children,∃ p ∈ parents,∃ b : Bool,v=p++[b]) :
    (∑ v ∈ children,T.effectiveWeight B v) ≤ 2*(∑ p ∈ parents,T.effectiveWeight B p) :=
  binary_child_weight_budget children parents (T.effectiveWeight B) hparents
    (T.effectiveWeight_nonneg B) (fun p hp b => T.child_weight_le hT B hB p b)

end
end SilverAudit.Bands
