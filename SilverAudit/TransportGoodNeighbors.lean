-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TransportMaskSupport

namespace SilverAudit.Transport
open Bands
open scoped Classical
noncomputable section
set_option maxHeartbeats 7500000

theorem outside_transport_parent (T : ScheduleTree) (A : Finset (List Bool)) (B Λ η l r L : ℝ)
    (v : List Bool) (hv : v ∈ T.effectiveOpenBand B l r\transportExcluded T A B Λ η l r L) :
    v ≠ [] ∧ v.dropLast ∈ T.effectiveOpenBand B l r ∧ T.IsJointGood v.dropLast B Λ η := by
  let V := T.effectiveOpenBand B l r
  let Bad := transportExcluded T A B Λ η l r L
  obtain ⟨hvV,hnot⟩ := Finset.mem_sdiff.mp hv
  have hroot : v ∉ forestRoots V := fun h => hnot (transportExcluded_roots T A B Λ η l r L h)
  have hvne : v ≠ [] := fun h => hroot (Finset.mem_filter.mpr ⟨hvV,Or.inl h⟩)
  have hpV : v.dropLast ∈ V := by
    by_contra h
    exact hroot (Finset.mem_filter.mpr ⟨hvV,Or.inr h⟩)
  have hgood : T.IsJointGood v.dropLast B Λ η := by
    by_contra hn
    have hpBad : v.dropLast ∈ T.jointBadVertices (T.effectiveVertexBand B l r) B Λ η :=
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpV).1,hn⟩
    have hvF : v ∈ exceptionalParentChildren T B Λ η l r L := Finset.mem_filter.mpr
      ⟨hvV,v.dropLast,Finset.mem_union_left _ hpBad,v.getLast hvne,(List.dropLast_append_getLast hvne).symm⟩
    exact hnot (Finset.mem_union_left _ (Finset.mem_union_right _ hvF))
  exact ⟨hvne,hpV,hgood⟩

/-- Every upward or downward step before reaching the actual excluded set
exists in the band and can decrease distance by at most the fixed width. -/
theorem outside_transport_distance_steps : ∃ δ : ℝ,0<δ ∧
    ∀ (T : ScheduleTree) (A : Finset (List Bool)) (B Λ η l r L : ℝ),
    T.Cartesian → 2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → 2*Real.log Silver.rho+2 ≤ L →
    (∀ v ∈ A,T.IsJointGood v B Λ η) →
    let V := T.effectiveOpenBand B l r
    let Bad := transportExcluded T A B Λ η l r L
    let distance := bandDistance T V Bad B
    ∀ v ∈ V\Bad,v ≠ [] ∧ v.dropLast ∈ V ∧ distance v-L ≤ distance v.dropLast ∧
      ∀ b : Bool,v++[b] ∈ V ∧ distance v-L ≤ distance (v++[b]) := by
  obtain ⟨δ,hδ,hconstants⟩ := good_forest_edge_constants
  refine ⟨δ,hδ,?_⟩
  intro T A B Λ η l r L hT hB hΛ hη hηδ hL hA
  dsimp only
  let V := T.effectiveOpenBand B l r
  let Bad := transportExcluded T A B Λ η l r L
  let distance := bandDistance T V Bad B
  have hroots : forestRoots V ⊆ Bad := transportExcluded_roots T A B Λ η l r L
  intro v hv
  have hvV := (Finset.mem_sdiff.mp hv).1
  obtain ⟨hvne,hpV,hpGood⟩ := outside_transport_parent T A B Λ η l r L v hv
  have hvGood := outside_transport_good T A B Λ η l r L hA v hv
  let b := v.getLast hvne
  have heq : v.dropLast++[b]=v := List.dropLast_append_getLast hvne
  have hgood := hconstants T v.dropLast b B Λ η hB hΛ hη hηδ hpGood.1 (by rw [heq]; exact hvGood.1)
  rw [heq] at hgood
  have hgap0 : 0 ≤ Real.log (T.vertexValue v.dropLast-B)-Real.log (T.vertexValue v-B) := by
    linarith only [hgood.1,Silver.log_rho_positive]
  have hgap : |Real.log (T.vertexValue v-B)-Real.log (T.vertexValue v.dropLast-B)| ≤ L := by
    rw [abs_sub_comm,abs_of_nonneg hgap0]
    linarith only [hgood.2.1,hL]
  have hparentDistance := (abs_le.mp (bandDistance_parent_edge T V Bad B hroots v hvV hvne hpV)).2
  refine ⟨hvne,hpV,by change bandDistance T V Bad B v-L ≤ bandDistance T V Bad B v.dropLast; linarith only [hparentDistance,hgap],?_⟩
  intro c
  obtain ⟨hcV,hcgap0,hcgap⟩ := outside_transport_child_gap T hT A B Λ η l r L (by linarith) hA v hv c
  have hcne : v++[c] ≠ [] := by simp
  have hcdrop : (v++[c]).dropLast=v := by simp
  have hcDist := bandDistance_parent_edge T V Bad B hroots (v++[c]) hcV hcne (by rwa [hcdrop])
  rw [hcdrop] at hcDist
  have hcGap : |Real.log (T.vertexValue (v++[c])-B)-Real.log (T.vertexValue v-B)| ≤ L := by
    rw [abs_sub_comm,abs_of_nonneg hcgap0]
    exact hcgap
  refine ⟨hcV,?_⟩
  have hh := (abs_le.mp hcDist).1
  change bandDistance T V Bad B v-L ≤ bandDistance T V Bad B (v++[c])
  linarith only [hh,hcGap]

end
end SilverAudit.Transport
