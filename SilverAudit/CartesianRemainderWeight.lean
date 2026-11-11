-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.AbsoluteGainPartition

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 2800000

theorem sum_union_le_nonneg {α : Type*} [DecidableEq α] (A B : Finset α) (w : α → ℝ) (hw : ∀ v,0 ≤ w v) :
    (∑ v ∈ A∪B,w v) ≤ (∑ v ∈ A,w v)+(∑ v ∈ B,w v) := by
  have hh := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := w)
  have hi : 0 ≤ ∑ v ∈ A∩B,w v := Finset.sum_nonneg (fun v hv => hw v)
  linarith

/-- All exceptional vertices can be charged to nongood vertices, upper-cut
frontier roots, or one of the two actual children of a nongood parent. -/
theorem cartesian_remainder_weight_bound (T : ScheduleTree) (hT : T.Cartesian) (B : ℝ) (hB : 0 ≤ B)
    (rest ownBad frontier parents : Finset (List Bool))
    (hcover : ∀ v ∈ rest,v ∈ ownBad ∨ v ∈ frontier ∨ ∃ p ∈ parents,∃ b : Bool,v=p++[b]) :
    (∑ v ∈ rest,T.effectiveWeight B v) ≤
      (∑ v ∈ ownBad,T.effectiveWeight B v)+(∑ v ∈ frontier,T.effectiveWeight B v)+
        2*(∑ p ∈ parents,T.effectiveWeight B p) := by
  classical
  let children := rest.filter (fun v => ∃ p ∈ parents,∃ b : Bool,v=p++[b])
  have hc : ∀ v ∈ children,∃ p ∈ parents,∃ b : Bool,v=p++[b] :=
    fun v hv => (Finset.mem_filter.mp hv).2
  have hchild := T.children_weight_budget hT B hB children parents hc
  have hsubset : rest ⊆ (ownBad∪frontier)∪children := by
    intro v hv
    rcases hcover v hv with hh | hh | hh
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hh)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hh)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv,hh⟩)
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hsubset
    (fun v hv hnot => T.effectiveWeight_nonneg B v)
  have houter := sum_union_le_nonneg (ownBad∪frontier) children (T.effectiveWeight B) (T.effectiveWeight_nonneg B)
  have hinner := sum_union_le_nonneg ownBad frontier (T.effectiveWeight B) (T.effectiveWeight_nonneg B)
  linarith

end
end SilverAudit.Bands
