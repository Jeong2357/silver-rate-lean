-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TransportTargetSet

namespace SilverAudit.Transport
open Bands
open scoped Classical
noncomputable section
set_option maxHeartbeats 7500000

theorem topLayer_bottom_cover (T : ScheduleTree) (B l r L : ℝ) :
    topLayer T B l r L ⊆ T.bottomLayer B (max l (r-L)) r L := by
  intro v hv
  obtain ⟨hband,htop⟩ := Finset.mem_filter.mp hv
  obtain ⟨hvpath,hvB,hlog⟩ := Finset.mem_filter.mp hband
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hvpath,hvB,max_le hlog.1 htop,hlog.2⟩,?_⟩
  linarith only [hlog.2,le_max_right l (r-L)]

theorem band_roots_frontier (T : ScheduleTree) (hT : T.Cartesian) (B l r : ℝ) :
    forestRoots (T.effectiveOpenBand B l r) ⊆ T.frontierPaths (B+Real.exp r) := by
  intro v hv
  obtain ⟨hopen,hroot⟩ := Finset.mem_filter.mp hv
  obtain ⟨hband,hlo⟩ := Finset.mem_filter.mp hopen
  obtain ⟨hvpath,hvB,hlog⟩ := Finset.mem_filter.mp hband
  have hvθ : T.vertexValue v ≤ B+Real.exp r := by
    have hh := (Real.log_le_iff_le_exp (sub_pos.mpr hvB)).mp hlog.2
    linarith
  rcases hroot with rfl | hpnot
  · exact T.frontier_root_mem _ hvθ
  · by_cases hvne : v=[]
    · subst v
      exact T.frontier_root_mem _ hvθ
    · let b := v.getLast hvne
      have heq : v.dropLast++[b]=v := List.dropLast_append_getLast hvne
      have hp := T.parent_priority hT v.dropLast b (by rwa [heq])
      rw [heq] at hp
      have hpB : B<T.vertexValue v.dropLast := hvB.trans_le hp.2
      have hplow : l<Real.log (T.vertexValue v.dropLast-B) :=
        hlo.trans_le (Real.log_le_log (sub_pos.mpr hvB) (sub_le_sub_right hp.2 B))
      have hphi : r<Real.log (T.vertexValue v.dropLast-B) := by
        by_contra hn
        exact hpnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp.1,hpB,hplow.le,le_of_not_gt hn⟩,hplow⟩)
      have hpθ : B+Real.exp r<T.vertexValue v.dropLast := by
        have hh := (Real.lt_log_iff_exp_lt (sub_pos.mpr hpB)).mp hphi
        linarith
      rw [← heq]
      exact T.frontier_child_mem hT _ v.dropLast b (by rwa [heq]) hpθ (by rwa [heq])

theorem transport_target_weight_finite (T : ScheduleTree) (hT : T.Cartesian) (A : Finset (List Bool))
    (B Λ η l r ell : ℝ) (hB : 0 ≤ B) :
    (∑ v ∈ transportExcluded T A B Λ η l r ell,T.effectiveWeight B v) ≤
      (∑ v ∈ T.effectiveOpenBand B l r\A,T.effectiveWeight B v)+
        3*(∑ v ∈ T.jointDelayedVertices B Λ η l r ell,T.effectiveWeight B v)+
        (∑ v ∈ T.bottomLayer B l r ell,T.effectiveWeight B v)+
        (∑ v ∈ topLayer T B l r ell,T.effectiveWeight B v)+
        2*(∑ v ∈ T.jointBadVertices (T.effectiveVertexBand B l r) B Λ η,T.effectiveWeight B v)+
        (∑ v ∈ T.frontierPaths (B+Real.exp r),T.effectiveWeight B v) := by
  let V := T.effectiveOpenBand B l r
  let D := T.jointDelayedVertices B Λ η l r ell
  let E := T.bottomLayer B l r ell
  let F := topLayer T B l r ell
  let P := T.jointBadVertices (T.effectiveVertexBand B l r) B Λ η
  let Q := exceptionalParentChildren T B Λ η l r ell
  let w := T.effectiveWeight B
  have hQ := T.children_weight_budget hT B hB Q (P∪D) (fun v hv => (Finset.mem_filter.mp hv).2)
  have hPD := sum_union_le_nonneg P D w (T.effectiveWeight_nonneg B)
  have hD := Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_right : V∩D ⊆ D)
    (fun v hv hn => T.effectiveWeight_nonneg B v)
  have hE := Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_right : V∩E ⊆ E)
    (fun v hv hn => T.effectiveWeight_nonneg B v)
  have hF := Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_right : V∩F ⊆ F)
    (fun v hv hn => T.effectiveWeight_nonneg B v)
  have hRoots := Finset.sum_le_sum_of_subset_of_nonneg (band_roots_frontier T hT B l r)
    (fun v hv hn => T.effectiveWeight_nonneg B v)
  have h1 := sum_union_le_nonneg (V\A) (V∩D) w (T.effectiveWeight_nonneg B)
  have h2 := sum_union_le_nonneg ((V\A)∪(V∩D)) (V∩E) w (T.effectiveWeight_nonneg B)
  have h3 := sum_union_le_nonneg (((V\A)∪(V∩D))∪(V∩E)) (V∩F) w (T.effectiveWeight_nonneg B)
  have h4 := sum_union_le_nonneg ((((V\A)∪(V∩D))∪(V∩E))∪(V∩F)) Q w (T.effectiveWeight_nonneg B)
  have h5 := sum_union_le_nonneg (((((V\A)∪(V∩D))∪(V∩E))∪(V∩F))∪Q) (forestRoots V) w (T.effectiveWeight_nonneg B)
  change (∑ v ∈ (((((V\A)∪(V∩D))∪(V∩E))∪(V∩F))∪Q)∪forestRoots V,w v) ≤ _
  linarith only [hQ,hPD,hD,hE,hF,hRoots,h1,h2,h3,h4,h5]

end
end SilverAudit.Transport
