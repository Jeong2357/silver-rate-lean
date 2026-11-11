-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.DescendantExclusionLemma

namespace SilverAudit.Tiles
open Bands Set
noncomputable section
set_option maxHeartbeats 7000000

def SuitableGap (T : ScheduleTree) (Outer : Finset (List Bool)) (B η ell y : ℝ) (v : List Bool) : Prop :=
  v ∈ shallowCandidates Outer ∧ ¬T.Cancels v η ∧ |Real.log (T.vertexValue v-B)-y| ≤ ell

def badSuccessorGaps (T : ScheduleTree) (Outer : Finset (List Bool)) (B η ell y : ℝ) : Finset (List Bool) := by
  classical
  exact (T.frontierPaths (B+Real.exp y)).filter (fun v => ¬SuitableGap T Outer B η ell y v)

/-- Exhaustive source gap-failure classification. Every bad gap is an
upper-cut initial interval, a child of an exceptional birth parent, or
a visible interval rooted at an exceptional successor vertex. -/
theorem bad_successor_gap_cover (T : ScheduleTree) (hT : T.Cartesian) (B Λ η l r ell y : ℝ)
    (hB : 0 ≤ B) (hy : y ∈ Icc l r) (v : List Bool)
    (hv : v ∈ badSuccessorGaps T (T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η) B η ell y) :
    v ∈ T.frontierPaths (B+Real.exp r) ∨
      (∃ p ∈ birthExceptions T B Λ η l r ell,∃ b : Bool,v=p++[b]) ∨
      (v ∈ successorExceptions T B Λ η l r ell ∧
        y ∈ Icc (Real.log (T.vertexValue v-B)) (Real.log (T.vertexValue v-B)+ell)) := by
  classical
  obtain ⟨hfront,hbad⟩ := Finset.mem_filter.mp hv
  rcases frontier_initial_or_band_parent T hT B l r y hB hy v hfront with hinitial | ⟨hne,hparent⟩
  · exact Or.inl hinitial
  · right
    let p := v.dropLast
    let b := v.getLast hne
    have heq : p++[b]=v := List.dropLast_append_getLast hne
    have hp : p ∈ T.effectiveVertexBand B l r := (Finset.mem_filter.mp hparent).1
    by_cases hpbad : p ∈ birthExceptions T B Λ η l r ell
    · exact Or.inl ⟨p,hpbad,b,heq.symm⟩
    · have hchild := safe_birth_child_visible T hT B Λ η l r ell hB p hp hpbad b
      rw [heq] at hchild
      have hvBand : v ∈ T.effectiveVertexBand B l r := (Finset.mem_filter.mp hchild.1).1
      have hvB : B<T.vertexValue v := (Finset.mem_filter.mp hvBand).2.1
      have hvalue := T.frontier_value_le hT (B+Real.exp y) (add_nonneg hB (Real.exp_pos _).le) v hfront
      have hvy : Real.log (T.vertexValue v-B) ≤ y :=
        (Real.log_le_iff_le_exp (sub_pos.mpr hvB)).mpr (by linarith only [hvalue])
      have hyp := (frontier_gap_before_parent T B y v hfront hne).2
      have hwindow : y ∈ Icc (Real.log (T.vertexValue v-B)) (Real.log (T.vertexValue v-B)+ell) :=
        ⟨hvy,by change y<Real.log (T.vertexValue p-B) at hyp; linarith only [hyp,hchild.2.2]⟩
      by_cases hvbad : v ∈ successorExceptions T B Λ η l r ell
      · exact Or.inr ⟨hvbad,hwindow⟩
      · have hsafe := safe_successor_good T hT B Λ η l r ell hB v hvBand hvbad
        have hsuitable : SuitableGap T (T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η) B η ell y v := by
          refine ⟨Finset.mem_filter.mpr ⟨hsafe.1,hsafe.2.1 false,hsafe.2.1 true⟩,hsafe.2.2,?_⟩
          apply abs_le.mpr
          constructor <;> linarith only [hwindow.1,hwindow.2]
        exact False.elim (hbad hsuitable)

def activeCreatedGaps (T : ScheduleTree) (P : Finset (List Bool)) (θ : ℝ) : Finset (List Bool) :=
  ((P.product Finset.univ).filter (fun q => q.1++[q.2] ∈ T.frontierPaths θ)).image (fun q => q.1++[q.2])

def activeExceptionWindows (T : ScheduleTree) (R : Finset (List Bool)) (B ell y : ℝ) : Finset (List Bool) :=
  R.filter (fun v => y ∈ Icc (Real.log (T.vertexValue v-B)) (Real.log (T.vertexValue v-B)+ell))

theorem bad_successor_gap_finset_cover (T : ScheduleTree) (hT : T.Cartesian) (B Λ η l r ell y : ℝ)
    (hB : 0 ≤ B) (hy : y ∈ Icc l r) :
    badSuccessorGaps T (T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η) B η ell y ⊆
      (T.frontierPaths (B+Real.exp r) ∪ activeCreatedGaps T (birthExceptions T B Λ η l r ell) (B+Real.exp y)) ∪
        activeExceptionWindows T (successorExceptions T B Λ η l r ell) B ell y := by
  classical
  intro v hv
  rcases bad_successor_gap_cover T hT B Λ η l r ell y hB hy v hv with hi | hc | hr
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hi)
  · obtain ⟨p,hp,b,heq⟩ := hc
    have hfront := (Finset.mem_filter.mp hv).1
    have hc : v ∈ activeCreatedGaps T (birthExceptions T B Λ η l r ell) (B+Real.exp y) := by
      refine Finset.mem_image.mpr ⟨(p,b),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,Finset.mem_univ b⟩,?_⟩,heq.symm⟩
      change p++[b] ∈ T.frontierPaths (B+Real.exp y)
      rwa [heq] at hfront
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hc)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr hr)

end
end SilverAudit.Tiles
