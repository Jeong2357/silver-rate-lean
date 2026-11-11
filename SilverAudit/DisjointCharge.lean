-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.DelayedChildGeometry

namespace SilverAudit.Bands
open Set
noncomputable section
set_option maxHeartbeats 2400000

theorem disjoint_family_sum_le {α β : Type*} [DecidableEq β] (S : Finset α)
    (A : α → Finset β) (B : Finset β) (f : β → ℝ)
    (hdis : Set.PairwiseDisjoint (↑S) A) (hsub : ∀ i ∈ S,A i ⊆ B)
    (hpos : ∀ q ∈ B,0 ≤ f q) :
    (∑ i ∈ S,∑ q ∈ A i,f q) ≤ ∑ q ∈ B,f q := by
  classical
  rw [← Finset.sum_biUnion hdis]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro q hq
    obtain ⟨i,hi,hqi⟩ := Finset.mem_biUnion.mp hq
    exact hsub i hi hqi
  · intro q hq hnot
    exact hpos q hq

theorem partial_injective_sum_le {α β : Type*} [DecidableEq β] (S : Finset α)
    (active : α → Prop) [DecidablePred active] (f : α → β) (B : Finset β) (g : β → ℝ)
    (hinj : Set.InjOn f (↑S)) (hmap : ∀ i ∈ S,active i → f i ∈ B)
    (hpos : ∀ q ∈ B,0 ≤ g q) :
    (∑ i ∈ S,if active i then g (f i) else 0) ≤ ∑ q ∈ B,g q := by
  classical
  let A := S.filter active
  have hinjA : Set.InjOn f (↑A) := by
    intro i hi j hj heq
    exact hinj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 heq
  calc
    _ = ∑ i ∈ A,g (f i) := by simp only [A,Finset.sum_filter]
    _ = ∑ q ∈ A.image f,g q := (Finset.sum_image hinjA).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro q hq
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨hiS,hia⟩ := Finset.mem_filter.mp hi
        exact hmap i hiS hia
      · intro q hq hnot
        exact hpos q hq

end
end SilverAudit.Bands
