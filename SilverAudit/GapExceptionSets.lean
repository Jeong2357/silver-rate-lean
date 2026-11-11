-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.VisibleChildGeometry

namespace SilverAudit.Tiles
open Bands
noncomputable section
set_option maxHeartbeats 6800000

def birthExceptions (T : ScheduleTree) (B Λ η l r ell : ℝ) : Finset (List Bool) :=
  (T.jointBadVertices (T.effectiveVertexBand B l r) B Λ η ∪ T.jointDelayedVertices B Λ η l r ell) ∪
    T.bottomLayer B l r ell

def successorExceptions (T : ScheduleTree) (B Λ η l r ell : ℝ) : Finset (List Bool) :=
  (birthExceptions T B Λ η l r ell ∪ T.closeBadChildParents B Λ η l r ell) ∪
    T.cancellationVertices B Λ η l r

theorem birthExceptions_subset (T : ScheduleTree) (B Λ η l r ell : ℝ) :
    birthExceptions T B Λ η l r ell ⊆ T.effectiveVertexBand B l r := by
  classical
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · rcases Finset.mem_union.mp hp with hp | hp
    · exact (Finset.mem_filter.mp hp).1
    · exact (Finset.mem_filter.mp hp).1
  · exact (Finset.mem_filter.mp hp).1

theorem successorExceptions_subset (T : ScheduleTree) (B Λ η l r ell : ℝ) :
    successorExceptions T B Λ η l r ell ⊆ T.effectiveVertexBand B l r := by
  classical
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · rcases Finset.mem_union.mp hp with hp | hp
    · exact birthExceptions_subset T B Λ η l r ell hp
    · exact (Finset.mem_filter.mp hp).1
  · exact (Finset.mem_filter.mp hp).1

theorem safe_birth_child_visible (T : ScheduleTree) (hT : T.Cartesian) (B Λ η l r ell : ℝ)
    (hB : 0 ≤ B) (p : List Bool) (hp : p ∈ T.effectiveVertexBand B l r)
    (hne : p ∉ birthExceptions T B Λ η l r ell) :
    ∀ b : Bool,p++[b] ∈ T.effectiveOpenBand B l r ∧
      0 ≤ Real.log (T.vertexValue p-B)-Real.log (T.vertexValue (p++[b])-B) ∧
      Real.log (T.vertexValue p-B)-Real.log (T.vertexValue (p++[b])-B) ≤ ell := by
  classical
  simp only [birthExceptions,Finset.mem_union,not_or] at hne
  obtain ⟨⟨hbad,hdelayed⟩,hbottom⟩ := hne
  have hgood : T.IsJointGood p B Λ η := by
    by_contra hn
    exact hbad (Finset.mem_filter.mpr ⟨hp,hn⟩)
  have hbot : l+ell<Real.log (T.vertexValue p-B) := by
    by_contra hn
    exact hbottom (Finset.mem_filter.mpr ⟨hp,le_of_not_gt hn⟩)
  intro b
  apply child_visible_of_not_delayed T hT B l r ell hB p b hp hbot
  intro hd
  exact hdelayed (Finset.mem_filter.mpr ⟨hp,hgood,b,hd⟩)

theorem jointGoodOpen_subset_closed (T : ScheduleTree) (B Λ η l r : ℝ) :
    T.jointGoodVertices (T.effectiveOpenBand B l r) B Λ η ⊆
      T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η := by
  classical
  intro p hp
  obtain ⟨hopen,hgood⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hopen).1,hgood⟩

theorem safe_successor_good (T : ScheduleTree) (hT : T.Cartesian) (B Λ η l r ell : ℝ)
    (hB : 0 ≤ B) (p : List Bool) (hp : p ∈ T.effectiveVertexBand B l r)
    (hne : p ∉ successorExceptions T B Λ η l r ell) :
    p ∈ T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η ∧
      (∀ b : Bool,p++[b] ∈ T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η) ∧ ¬T.Cancels p η := by
  classical
  simp only [successorExceptions,birthExceptions,Finset.mem_union,not_or] at hne
  obtain ⟨⟨⟨⟨hbad,hdelayed⟩,hbottom⟩,hclose⟩,hcancel⟩ := hne
  have hgood : T.IsJointGood p B Λ η := by
    by_contra hn
    exact hbad (Finset.mem_filter.mpr ⟨hp,hn⟩)
  refine ⟨Finset.mem_filter.mpr ⟨hp,hgood⟩,?_,?_⟩
  · intro b
    exact jointGoodOpen_subset_closed T B Λ η l r
      (safe_parent_children T hT B Λ η l r ell hB p hp hgood hdelayed hbottom hclose b).1
  · intro hc
    exact hcancel (Finset.mem_filter.mpr ⟨hp,hgood,hc⟩)

end
end SilverAudit.Tiles
