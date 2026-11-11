-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.BandDistanceGeometry

namespace SilverAudit.Transport
open Bands
open scoped Classical
noncomputable section
set_option maxHeartbeats 7500000

def topLayer (T : ScheduleTree) (B l r L : ℝ) : Finset (List Bool) :=
  (T.effectiveVertexBand B l r).filter (fun v => r-L ≤ Real.log (T.vertexValue v-B))

def exceptionalParentChildren (T : ScheduleTree) (B Λ η l r ell : ℝ) : Finset (List Bool) :=
  (T.effectiveOpenBand B l r).filter (fun v =>
    ∃ p ∈ T.jointBadVertices (T.effectiveVertexBand B l r) B Λ η∪T.jointDelayedVertices B Λ η l r ell,
      ∃ b : Bool,v=p++[b])

/-- The literal finite target family for the forest distance. Nongood
children are already excluded by V\A, so including them in the parent
family gives the same total target set whenever A consists of good tiles. -/
def transportExcluded (T : ScheduleTree) (A : Finset (List Bool)) (B Λ η l r ell : ℝ) : Finset (List Bool) :=
  let V := T.effectiveOpenBand B l r
  (((((V\A)∪(V∩T.jointDelayedVertices B Λ η l r ell))∪(V∩T.bottomLayer B l r ell))∪
    (V∩topLayer T B l r ell))∪exceptionalParentChildren T B Λ η l r ell)∪forestRoots V

theorem transportExcluded_subset (T : ScheduleTree) (A : Finset (List Bool)) (B Λ η l r ell : ℝ) :
    transportExcluded T A B Λ η l r ell ⊆ T.effectiveOpenBand B l r := by
  intro v hv
  rcases Finset.mem_union.mp hv with h | h
  · rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp h with h | h
        · rcases Finset.mem_union.mp h with h | h
          · exact (Finset.mem_sdiff.mp h).1
          · exact (Finset.mem_inter.mp h).1
        · exact (Finset.mem_inter.mp h).1
      · exact (Finset.mem_inter.mp h).1
    · exact (Finset.mem_filter.mp h).1
  · exact (Finset.mem_filter.mp h).1

theorem transportExcluded_roots (T : ScheduleTree) (A : Finset (List Bool)) (B Λ η l r ell : ℝ) :
    forestRoots (T.effectiveOpenBand B l r) ⊆ transportExcluded T A B Λ η l r ell :=
  Finset.subset_union_right

theorem outside_transport_good (T : ScheduleTree) (A : Finset (List Bool)) (B Λ η l r ell : ℝ)
    (hA : ∀ v ∈ A,T.IsJointGood v B Λ η) (v : List Bool)
    (hv : v ∈ T.effectiveOpenBand B l r\transportExcluded T A B Λ η l r ell) : T.IsJointGood v B Λ η := by
  obtain ⟨hvV,hnot⟩ := Finset.mem_sdiff.mp hv
  apply hA v
  by_contra hn
  exact hnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvV,hn⟩))))))

theorem outside_transport_not_delayed (T : ScheduleTree) (A : Finset (List Bool)) (B Λ η l r ell : ℝ)
    (v : List Bool) (hv : v ∈ T.effectiveOpenBand B l r\transportExcluded T A B Λ η l r ell) :
    v ∉ T.jointDelayedVertices B Λ η l r ell := by
  intro hd
  obtain ⟨hvV,hnot⟩ := Finset.mem_sdiff.mp hv
  exact hnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvV,hd⟩))))))

theorem outside_transport_not_bottom (T : ScheduleTree) (A : Finset (List Bool)) (B Λ η l r ell : ℝ)
    (v : List Bool) (hv : v ∈ T.effectiveOpenBand B l r\transportExcluded T A B Λ η l r ell) :
    v ∉ T.bottomLayer B l r ell := by
  intro hd
  obtain ⟨hvV,hnot⟩ := Finset.mem_sdiff.mp hv
  exact hnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvV,hd⟩)))))

/-- Every edge with parent outside the actual target set has bounded
length, including edges ending at bad vertices. This removes the possible
bad non-band collar-root case once the radius is at least ell. -/
theorem outside_transport_child_gap (T : ScheduleTree) (hT : T.Cartesian) (A : Finset (List Bool))
    (B Λ η l r ell : ℝ) (hB : 0 ≤ B) (hA : ∀ v ∈ A,T.IsJointGood v B Λ η)
    (p : List Bool) (hp : p ∈ T.effectiveOpenBand B l r\transportExcluded T A B Λ η l r ell) (b : Bool) :
    p++[b] ∈ T.effectiveOpenBand B l r ∧
      0 ≤ Real.log (T.vertexValue p-B)-Real.log (T.vertexValue (p++[b])-B) ∧
      Real.log (T.vertexValue p-B)-Real.log (T.vertexValue (p++[b])-B) ≤ ell := by
  have hpband := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1
  have hgood := outside_transport_good T A B Λ η l r ell hA p hp
  have hbottom : l+ell<Real.log (T.vertexValue p-B) := by
    by_contra hn
    exact outside_transport_not_bottom T A B Λ η l r ell p hp (Finset.mem_filter.mpr ⟨hpband,le_of_not_gt hn⟩)
  have hdelay : ¬T.DelayedChild p b B l ell := by
    intro hd
    exact outside_transport_not_delayed T A B Λ η l r ell p hp
      (Finset.mem_filter.mpr ⟨hpband,hgood,b,hd⟩)
  exact Tiles.child_visible_of_not_delayed T hT B l r ell hB p b hpband hbottom hdelay

end
end SilverAudit.Transport
