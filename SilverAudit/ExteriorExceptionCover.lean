-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ExteriorLineBand

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 4200000

def ScheduleTree.ExteriorException (T : ScheduleTree) (v : List Bool) (B Λ η l r : ℝ) : Prop :=
  ∃ p : List Bool,∃ j : ℕ,v=exteriorLine p (j+1) ∧
    (p ∉ T.effectiveVertexBand B l r ∨
      (∃ i : ℕ,i ≤ j+1 ∧ ¬T.IsJointGood (exteriorLine p i) B Λ η) ∨ T.Cancels p η)

def ScheduleTree.exteriorExceptions (T : ScheduleTree) (B Λ η l r : ℝ) : Finset (List Bool) := by
  classical
  exact (T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η).filter (fun v => T.ExteriorException v B Λ η l r)

def ScheduleTree.exteriorTargets (T : ScheduleTree) (B Λ η l r : ℝ) : Finset (List Bool) :=
  (T.jointBadVertices (T.effectiveVertexBand B l r) B Λ η∪T.cancellationVertices B Λ η l r)∪
    T.frontierPaths (B+Real.exp r)

/-- The exceptional-set assignment is constructed from the actual finite
exterior line. All vertices after the assigned target are proved good. -/
theorem exterior_exception_cover (T : ScheduleTree) (hT : T.Cartesian) (B Λ η l r : ℝ) :
    ∀ v ∈ T.exteriorExceptions B Λ η l r,∃ p ∈ T.exteriorTargets B Λ η l r,
      T.GuardedRightBranch p v B Λ η := by
  classical
  intro v hv
  obtain ⟨hvgoodband,hvex⟩ := Finset.mem_filter.mp hv
  have hvband := (Finset.mem_filter.mp hvgoodband).1
  obtain ⟨p,j,heq,hex⟩ := hvex
  have hend : exteriorLine p (j+1) ∈ T.effectiveVertexBand B l r := by rwa [← heq]
  have hex' : exteriorLine p 0 ∉ T.effectiveVertexBand B l r ∨
      (∃ i : ℕ,i ≤ j+1 ∧ ¬T.IsJointGood (exteriorLine p i) B Λ η) ∨ T.Cancels (exteriorLine p 0) η := hex
  obtain ⟨s,hsN,hassign,hgood⟩ := finite_line_assignment (exteriorLine p) (j+1)
    (fun v => v ∈ T.effectiveVertexBand B l r) (fun v => T.IsJointGood v B Λ η) (fun v => T.Cancels v η)
    hend (exteriorLine_band_suffix T hT p (j+1) B l r hend) hex'
  have htarget : exteriorLine p s ∈ T.exteriorTargets B Λ η l r := by
    rcases hassign with hbad | ⟨hs0,hband,hg,hcancel⟩ | ⟨hzero,hband,hfirst⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr hbad))
    · subst s
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hband,hg,hcancel⟩))
    · exact Finset.mem_union_right _ (exteriorLine_first_frontier T hT p s (j+1) B l r hsN hend hzero hband hfirst)
  refine ⟨exteriorLine p s,htarget,?_⟩
  rw [heq]
  exact exteriorLine_guarded_suffix T p s (j+1) B Λ η hsN (fun i hsi hi => (hgood i hsi hi).1)

theorem exterior_exception_weight : ∃ δ : ℝ,0<δ ∧ ∀ (T : ScheduleTree) (B Λ η l r : ℝ),
    T.Cartesian → 2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ →
      (∑ v ∈ T.exteriorExceptions B Λ η l r,T.effectiveWeight B v) ≤
        9*((∑ p ∈ T.jointBadVertices (T.effectiveVertexBand B l r) B Λ η,T.effectiveWeight B p)+
          (∑ p ∈ T.cancellationVertices B Λ η l r,T.effectiveWeight B p)+
          ∑ p ∈ T.frontierPaths (B+Real.exp r),T.effectiveWeight B p) := by
  obtain ⟨δ,hδ,hbranch⟩ := guarded_right_branches_budget
  refine ⟨δ,hδ,fun T B Λ η l r hT hB hΛ hη hηδ => ?_⟩
  classical
  let V := T.exteriorExceptions B Λ η l r
  let P := T.exteriorTargets B Λ η l r
  have hcover := exterior_exception_cover T hT B Λ η l r
  have hb := sum_covered_weight V P (fun p v => T.GuardedRightBranch p v B Λ η)
    (T.effectiveWeight B) (T.effectiveWeight B) 9 (T.effectiveWeight_nonneg B) hcover (fun p hp =>
      hbranch T p (V.filter (fun v => T.GuardedRightBranch p v B Λ η)) B Λ η hT hB hΛ hη hηδ
        (fun v hv => (Finset.mem_filter.mp hv).2))
  let bad := T.jointBadVertices (T.effectiveVertexBand B l r) B Λ η
  let cancel := T.cancellationVertices B Λ η l r
  let roots := T.frontierPaths (B+Real.exp r)
  have houter := sum_union_le_nonneg (bad∪cancel) roots (T.effectiveWeight B) (T.effectiveWeight_nonneg B)
  have hinner := sum_union_le_nonneg bad cancel (T.effectiveWeight B) (T.effectiveWeight_nonneg B)
  change (∑ v ∈ V,T.effectiveWeight B v) ≤ 9*(∑ p ∈ (bad∪cancel)∪roots,T.effectiveWeight B p) at hb
  nlinarith only [hb,houter,hinner]

theorem exterior_nonexception_properties (T : ScheduleTree) (v : List Bool) (B Λ η l r : ℝ)
    (hv : v.all id ≠ true) (hgood : v ∈ T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η)
    (hnot : v ∉ T.exteriorExceptions B Λ η l r) :
    let p := exteriorAddress v hv
    ∃ j : ℕ,v=exteriorLine p (j+1) ∧ p ∈ T.effectiveVertexBand B l r ∧
      (∀ i : ℕ,i ≤ j+1 → T.IsJointGood (exteriorLine p i) B Λ η) ∧ ¬T.Cancels p η := by
  classical
  let p := exteriorAddress v hv
  obtain ⟨j,hj⟩ := exteriorAddress_spec v hv
  have heq : v=exteriorLine p (j+1) := hj
  have hnone : ¬(p ∉ T.effectiveVertexBand B l r ∨
      (∃ i : ℕ,i ≤ j+1 ∧ ¬T.IsJointGood (exteriorLine p i) B Λ η) ∨ T.Cancels p η) := by
    intro hex
    exact hnot (Finset.mem_filter.mpr ⟨hgood,p,j,heq,hex⟩)
  refine ⟨j,heq,?_,?_,?_⟩
  · by_contra hn
    exact hnone (Or.inl hn)
  · intro i hi
    by_contra hn
    exact hnone (Or.inr (Or.inl ⟨i,hi,hn⟩))
  · intro hc
    exact hnone (Or.inr (Or.inr hc))

end
end SilverAudit.Bands
