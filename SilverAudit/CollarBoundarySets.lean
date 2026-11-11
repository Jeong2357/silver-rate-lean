-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.BandCollarVolume

namespace SilverAudit.Transport
open Bands
noncomputable section
set_option maxHeartbeats 7500000

def regularCollarRoots (V Bad U : Finset (List Bool)) : Finset (List Bool) :=
  (forestRoots U).filter (fun v => v ∉ Bad ∧ v ∉ forestRoots V)

theorem regularCollarRoots_parent (V Bad U : Finset (List Bool)) (hUV : U ⊆ V)
    (v : List Bool) (hv : v ∈ regularCollarRoots V Bad U) :
    v ∈ U ∧ v ∉ Bad ∧ v ≠ [] ∧ v.dropLast ∈ V ∧ v.dropLast ∉ U := by
  obtain ⟨hroot,hBad,hBandRoot⟩ := Finset.mem_filter.mp hv
  obtain ⟨hvU,hroot⟩ := Finset.mem_filter.mp hroot
  have hvV := hUV hvU
  have hn : ¬(v=[] ∨ v.dropLast ∉ V) := fun h => hBandRoot (Finset.mem_filter.mpr ⟨hvV,h⟩)
  have hvne : v ≠ [] := fun h => hn (Or.inl h)
  have hpV : v.dropLast ∈ V := by
    by_contra h
    exact hn (Or.inr h)
  exact ⟨hvU,hBad,hvne,hpV,hroot.resolve_left hvne⟩

theorem regularCollarRoots_disjoint (V Bad U U' : Finset (List Bool)) (hUV : U ⊆ V)
    (hjoin : ∀ v ∈ regularCollarRoots V Bad U,v.dropLast ∈ U') :
    Disjoint (regularCollarRoots V Bad U) (regularCollarRoots V Bad U') := by
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  have hvne := (regularCollarRoots_parent V Bad U hUV v hv).2.2.1
  have hroot := (Finset.mem_filter.mp (Finset.mem_filter.mp hv').1).2
  exact (hroot.resolve_left hvne) (hjoin v hv)

theorem collarSet_mono (V : Finset (List Bool)) (distance : List Bool → ℝ) :
    Monotone (collarSet V distance) := by
  intro a b hab v hv
  obtain ⟨hvV,hva⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨hvV,hva.trans hab⟩

theorem collarSet_subset (V : Finset (List Bool)) (distance : List Bool → ℝ) (τ : ℝ) :
    collarSet V distance τ ⊆ V := Finset.filter_subset _ _

theorem collar_roots_pairwise_disjoint (V Bad : Finset (List Bool)) (U : ℕ → Finset (List Bool))
    (hmono : Monotone U) (hUV : ∀ j,U j ⊆ V)
    (hjoin : ∀ j,∀ v ∈ regularCollarRoots V Bad (U j),v.dropLast ∈ U (j+1)) :
    Pairwise (fun i j => Disjoint (regularCollarRoots V Bad (U i)) (regularCollarRoots V Bad (U j))) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact regularCollarRoots_disjoint V Bad (U i) (U j) (hUV i)
      (fun v hv => hmono (by omega) (hjoin i v hv))
  · exact (regularCollarRoots_disjoint V Bad (U j) (U i) (hUV j)
      (fun v hv => hmono (by omega) (hjoin j v hv))).symm

theorem former_collar_roots_internal (V Bad : Finset (List Bool)) (U : ℕ → Finset (List Bool))
    (hmono : Monotone U) (hUV : ∀ j,U j ⊆ V)
    (hjoin : ∀ j,∀ v ∈ regularCollarRoots V Bad (U j),v.dropLast ∈ U (j+1))
    (i j : ℕ) (hij : i<j) : regularCollarRoots V Bad (U i) ⊆ forestNonroots (U j) := by
  intro v hv
  obtain ⟨hvU,hBad,hvne,hpV,hpU⟩ := regularCollarRoots_parent V Bad (U i) (hUV i) v hv
  exact Finset.mem_filter.mpr ⟨hmono hij.le hvU,hvne,hmono (by omega) (hjoin i v hv)⟩

/-- Disjoint old collar boundaries charge distinct actual internal edges. -/
theorem past_collar_boundary_charge (V Bad : Finset (List Bool)) (U : ℕ → Finset (List Bool))
    (hmono : Monotone U) (hUV : ∀ j,U j ⊆ V)
    (hjoin : ∀ j,∀ v ∈ regularCollarRoots V Bad (U j),v.dropLast ∈ U (j+1))
    (I : Finset ℕ) (j : ℕ) (hI : ∀ i ∈ I,i<j) (cost : List Bool → ℝ)
    (hcost : ∀ v ∈ forestNonroots (U j),0 ≤ cost v) :
    (∑ i ∈ I,∑ v ∈ regularCollarRoots V Bad (U i),cost v) ≤
      ∑ v ∈ forestNonroots (U j),cost v := by
  classical
  have hdisj : Set.PairwiseDisjoint (↑I : Set ℕ) (fun i => regularCollarRoots V Bad (U i)) := by
    intro i hi k hk hik
    exact collar_roots_pairwise_disjoint V Bad U hmono hUV hjoin hik
  have hsub : I.biUnion (fun i => regularCollarRoots V Bad (U i)) ⊆ forestNonroots (U j) := by
    intro v hv
    obtain ⟨i,hi,hvi⟩ := Finset.mem_biUnion.mp hv
    exact former_collar_roots_internal V Bad U hmono hUV hjoin i j (hI i hi) hvi
  rw [← Finset.sum_biUnion hdisj]
  apply Finset.sum_le_sum_of_subset_of_nonneg hsub
  intro v hv hn
  exact hcost v hv

end
end SilverAudit.Transport
