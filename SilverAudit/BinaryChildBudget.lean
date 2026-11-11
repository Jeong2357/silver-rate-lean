-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CartesianRankCuts

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 2400000

/-- At most two chronological children can charge a given parent. -/
theorem binary_child_weight_budget (children parents : Finset (List Bool)) (w : List Bool → ℝ)
    (hparents : ∀ v ∈ children,∃ p ∈ parents,∃ b : Bool,v=p++[b])
    (hw : ∀ v,0 ≤ w v)
    (hchild : ∀ p ∈ parents,∀ b : Bool,w (p++[b]) ≤ w p) :
    (∑ v ∈ children,w v) ≤ 2*(∑ p ∈ parents,w p) := by
  classical
  let L := parents.image (fun p => p++[false])
  let R := parents.image (fun p => p++[true])
  have hsubset : children ⊆ L∪R := by
    intro v hv
    obtain ⟨p,hp,b,rfl⟩ := hparents v hv
    cases b
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p,hp,rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p,hp,rfl⟩)
  have hdis : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro v hvL hvR
    obtain ⟨p,hp,heq⟩ := Finset.mem_image.mp hvL
    obtain ⟨q,hq,heq'⟩ := Finset.mem_image.mp hvR
    have hlast := congrArg List.getLast? (heq.trans heq'.symm)
    simp at hlast
  have hsumL : (∑ v ∈ L,w v)=∑ p ∈ parents,w (p++[false]) := by
    rw [Finset.sum_image]
    intro p hp q hq heq
    exact List.append_cancel_right heq
  have hsumR : (∑ v ∈ R,w v)=∑ p ∈ parents,w (p++[true]) := by
    rw [Finset.sum_image]
    intro p hp q hq heq
    exact List.append_cancel_right heq
  have hfirst := Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun v hv hnot => hw v)
  rw [Finset.sum_union hdis,hsumL,hsumR] at hfirst
  have hleft := Finset.sum_le_sum (s := parents) (fun p hp => hchild p hp false)
  have hright := Finset.sum_le_sum (s := parents) (fun p hp => hchild p hp true)
  linarith

end
end SilverAudit.Bands
