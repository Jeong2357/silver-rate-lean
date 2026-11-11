-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.BinaryTileAddresses

namespace SilverAudit.Tiles
noncomputable section
set_option maxHeartbeats 3600000

theorem levelWords_pairwise_disjoint (S : Finset ℕ) : Set.PairwiseDisjoint (↑S) levelWords := by
  intro i hi j hj hij
  apply Finset.disjoint_left.mpr
  intro v hvi hvj
  exact hij (((mem_levelWords v i).mp hvi).symm.trans ((mem_levelWords v j).mp hvj))

theorem sum_prefixWords {α : Type*} [AddCommMonoid α] (d : ℕ) (f : List Bool → α) :
    (∑ v ∈ prefixWords d,f v)=∑ i ∈ Finset.range (d+1),∑ v ∈ levelWords i,f v := by
  classical
  unfold prefixWords
  rw [Finset.sum_biUnion (levelWords_pairwise_disjoint _)]

theorem prod_prefixWords {α : Type*} [CommMonoid α] (d : ℕ) (f : List Bool → α) :
    (∏ v ∈ prefixWords d,f v)=∏ i ∈ Finset.range (d+1),∏ v ∈ levelWords i,f v := by
  classical
  unfold prefixWords
  rw [Finset.prod_biUnion (levelWords_pairwise_disjoint _)]

/-- Exact counting identity for the complete-tile pairing: every interior
pivot through depth d and the exterior pivot occur exactly once. -/
theorem sum_followingTargets {α : Type*} [AddCommMonoid α] (d : ℕ) (f : Option (List Bool) → α) :
    (∑ v ∈ levelWords (d+1),f (followingTarget v))=
      f none+∑ i ∈ Finset.range (d+1),∑ v ∈ levelWords i,f (some v) := by
  classical
  have himage : (∑ t ∈ (levelWords (d+1)).image followingTarget,f t)=
      ∑ v ∈ levelWords (d+1),f (followingTarget v) :=
    Finset.sum_image (fun a ha b hb heq => followingTarget_injective_level d ha hb heq)
  rw [followingTarget_image] at himage
  rw [← himage,targetWords,Finset.sum_insert (by simp)]
  have hsome : (∑ t ∈ (prefixWords d).image some,f t)=∑ v ∈ prefixWords d,f (some v) :=
    Finset.sum_image (fun a ha b hb heq => Option.some.inj heq)
  rw [hsome,sum_prefixWords]

theorem prod_followingTargets {α : Type*} [CommMonoid α] (d : ℕ) (f : Option (List Bool) → α) :
    (∏ v ∈ levelWords (d+1),f (followingTarget v))=
      f none*(∏ i ∈ Finset.range (d+1),∏ v ∈ levelWords i,f (some v)) := by
  classical
  have himage : (∏ t ∈ (levelWords (d+1)).image followingTarget,f t)=
      ∏ v ∈ levelWords (d+1),f (followingTarget v) :=
    Finset.prod_image (fun a ha b hb heq => followingTarget_injective_level d ha hb heq)
  rw [followingTarget_image] at himage
  rw [← himage,targetWords,Finset.prod_insert (by simp)]
  have hsome : (∏ t ∈ (prefixWords d).image some,f t)=∏ v ∈ prefixWords d,f (some v) :=
    Finset.prod_image (fun a ha b hb heq => Option.some.inj heq)
  rw [hsome,prod_prefixWords]

end
end SilverAudit.Tiles
