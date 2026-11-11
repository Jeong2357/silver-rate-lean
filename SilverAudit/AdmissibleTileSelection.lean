-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.BandHalfExposureExclusion

namespace SilverAudit.Tiles
open Bands MeasureTheory
noncomputable section
set_option maxHeartbeats 7500000

def tileCandidates (T : ScheduleTree) (Outer M : Finset (List Bool))
    (u B Λ η l r : ℝ) : Finset (List Bool) := by
  classical
  exact (bandParentRoots T B Λ η l r\M).filter
    (fun v => ∀ q : List Bool,q.length ≤ tileDepth u+2 → v++q ∈ Outer)

def admissibleTiles (T : ScheduleTree) (Outer M : Finset (List Bool))
    (u B Λ η L l r : ℝ) : Finset (List Bool) := by
  classical
  let S := T.jointGoodVertices (T.effectiveOpenBand B l r) B Λ η
  exact (tileCandidates T Outer M u B Λ η l r).filter
    (fun v => Real.log Silver.rho/8 ≤ volume.real (visibleStartSet T Outer (S\M) u B Λ η L v))

theorem tileCandidates_parent (T : ScheduleTree) (Outer M : Finset (List Bool)) (u B Λ η l r : ℝ) :
    tileCandidates T Outer M u B Λ η l r ⊆ bandParentRoots T B Λ η l r := by
  classical
  intro v hv
  exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1

theorem tileCandidates_base (T : ScheduleTree) (Outer M : Finset (List Bool)) (u B Λ η l r : ℝ) :
    tileCandidates T Outer M u B Λ η l r ⊆
      T.jointGoodVertices (T.effectiveOpenBand B l r) B Λ η\M := by
  classical
  intro v hv
  obtain ⟨hparent,hM⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1
  exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hparent).1,hM⟩

theorem admissibleTiles_base (T : ScheduleTree) (Outer M : Finset (List Bool)) (u B Λ η L l r : ℝ) :
    admissibleTiles T Outer M u B Λ η L l r ⊆
      T.jointGoodVertices (T.effectiveOpenBand B l r) B Λ η\M := by
  classical
  exact (Finset.filter_subset _ _).trans (tileCandidates_base T Outer M u B Λ η l r)

/-- Exact finite union of all four source exclusion families. -/
theorem admissible_tiles_remainder (T : ScheduleTree) (Outer M : Finset (List Bool)) (u B Λ η L l r : ℝ) :
    let V := T.effectiveOpenBand B l r
    let S := T.jointGoodVertices V B Λ η
    let Q := tileCandidates T Outer M u B Λ η l r
    (∑ v ∈ V\admissibleTiles T Outer M u B Λ η L l r,T.effectiveWeight B v) ≤
      (∑ v ∈ V\bandParentRoots T B Λ η l r,T.effectiveWeight B v)+
        (∑ v ∈ M,T.effectiveWeight B v)+
        (∑ v ∈ missingDescendantRoots S Outer (tileDepth u+2),T.effectiveWeight B v)+
        (∑ v ∈ halfExposureFailures T Outer (S\M) Q u B Λ η L,T.effectiveWeight B v) := by
  classical
  dsimp only
  let V := T.effectiveOpenBand B l r
  let S := T.jointGoodVertices V B Λ η
  let Q := tileCandidates T Outer M u B Λ η l r
  let P := V\bandParentRoots T B Λ η l r
  let E := missingDescendantRoots S Outer (tileDepth u+2)
  let F := halfExposureFailures T Outer (S\M) Q u B Λ η L
  have hsub : V\admissibleTiles T Outer M u B Λ η L l r ⊆ ((P∪M)∪E)∪F := by
    intro v hv
    obtain ⟨hvV,hnot⟩ := Finset.mem_sdiff.mp hv
    by_cases hp : v ∈ bandParentRoots T B Λ η l r
    · by_cases hm : v ∈ M
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hm))
      · by_cases hd : ∀ q : List Bool,q.length ≤ tileDepth u+2 → v++q ∈ Outer
        · have hQ : v ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hp,hm⟩,hd⟩
          have hsmall : volume.real (visibleStartSet T Outer (S\M) u B Λ η L v)<Real.log Silver.rho/8 := by
            apply lt_of_not_ge
            intro hh
            exact hnot (Finset.mem_filter.mpr ⟨hQ,hh⟩)
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hQ,hsmall⟩)
        · have hfail : ∃ q : List Bool,q.length ≤ tileDepth u+2 ∧ v++q ∉ Outer := by
            push_neg at hd
            exact hd
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,hfail⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvV,hp⟩)))
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun v hv hn => T.effectiveWeight_nonneg B v)
  have h1 := sum_union_le_nonneg ((P∪M)∪E) F (T.effectiveWeight B) (T.effectiveWeight_nonneg B)
  have h2 := sum_union_le_nonneg (P∪M) E (T.effectiveWeight B) (T.effectiveWeight_nonneg B)
  have h3 := sum_union_le_nonneg P M (T.effectiveWeight B) (T.effectiveWeight_nonneg B)
  linarith only [hsum,h1,h2,h3]

end
end SilverAudit.Tiles
