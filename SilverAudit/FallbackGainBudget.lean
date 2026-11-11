-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ExposureWindowBounds

namespace SilverAudit.Tiles
open Bands
noncomputable section
set_option maxHeartbeats 6200000

theorem good_edge_parent_weight : ∃ δ : ℝ,0<δ ∧ ∀ (T : ScheduleTree) (p : List Bool) (b : Bool) (B Λ η : ℝ),
    2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → T.IsGood p B Λ η → T.IsGood (p++[b]) B Λ η →
      T.effectiveWeight B p ≤ 4*T.effectiveWeight B (p++[b]) := by
  obtain ⟨C,hC,δ0,hδ0,hbound⟩ := cartesian_good_edges
  let δ := min δ0 (1/(4*C))
  have hδ : 0<δ := lt_min hδ0 (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro T p b B Λ η hB hΛ hη hηδ hp hv
  have hη0 := hηδ.trans (min_le_left _ _)
  have hηC : C*η ≤ 1/4 := by
    have hm := (le_div_iff₀ (by positivity : 0<4*C)).mp (hηδ.trans (min_le_right _ _))
    nlinarith only [hm]
  have he := (hbound T p b B Λ η hB hΛ hη hη0 hp hv).2.2
  have hwp : 0<T.effectiveWeight B p := by
    unfold ScheduleTree.effectiveWeight
    rw [max_eq_left (sub_nonneg.mpr hp.1.le)]
    exact Real.rpow_pos_of_pos (sub_pos.mpr hp.1) _
  have hr : (1/4:ℝ) ≤ T.effectiveWeight B (p++[b])/T.effectiveWeight B p := by
    linarith only [(abs_le.mp he).1,hηC]
  have hm := (le_div_iff₀ hwp).mp hr
  nlinarith only [hm]

def shallowCandidates (Outer : Finset (List Bool)) : Finset (List Bool) :=
  Outer.filter (fun r => r++[false] ∈ Outer ∧ r++[true] ∈ Outer)

theorem visible_active_next_candidates (T : ScheduleTree) (Outer A : Finset (List Bool))
    (u B Λ η L y : ℝ) :
    activeNextVertices T (B+Real.exp y) (VisibleTilePair T Outer A u B Λ η L y) ⊆ shallowCandidates Outer := by
  intro v hv
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
  have hh := (activeCutPairs_mem T _ _ p hp).2
  exact Finset.mem_filter.mpr ⟨hh.neighbor,hh.neighbor_left,hh.neighbor_right⟩

/-- A fallback's three gain terms charge each root and each side's actual
child at most once. The reverse weight comparison is derived from the
uniform good-edge theorem rather than supplied as a hypothesis. -/
theorem fallback_gain_budget : ∃ δ : ℝ,0<δ ∧ ∀ (T : ScheduleTree) (Outer : Finset (List Bool)) (B Λ η : ℝ),
    2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → (∀ r ∈ Outer,T.IsGood r B Λ η) →
    (∑ r ∈ shallowCandidates Outer,T.effectiveWeight B r*fallbackGain T Λ r) ≤
      9*∑ v ∈ Outer,T.effectiveWeight B v*|T.effectiveGain v Λ| := by
  obtain ⟨δ,hδ,hparent⟩ := good_edge_parent_weight
  refine ⟨δ,hδ,?_⟩
  intro T Outer B Λ η hB hΛ hη hηδ hgood
  have hroot : (∑ r ∈ shallowCandidates Outer,T.effectiveWeight B r*|T.effectiveGain r Λ|) ≤
      ∑ v ∈ Outer,T.effectiveWeight B v*|T.effectiveGain v Λ| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun v hv hn => mul_nonneg (T.effectiveWeight_nonneg B v) (abs_nonneg _))
  have hchild (b : Bool) : (∑ r ∈ shallowCandidates Outer,T.effectiveWeight B r*|T.effectiveGain (r++[b]) Λ|) ≤
      4*∑ v ∈ Outer,T.effectiveWeight B v*|T.effectiveGain v Λ| := by
    have hmem : ∀ r ∈ shallowCandidates Outer,r ∈ Outer ∧ r++[b] ∈ Outer := by
      intro r hr
      obtain ⟨hr,hL,hR⟩ := Finset.mem_filter.mp hr
      cases b
      · exact ⟨hr,hL⟩
      · exact ⟨hr,hR⟩
    have hm := Finset.sum_le_sum (fun r hr => mul_le_mul_of_nonneg_right
      (hparent T r b B Λ η hB hΛ hη hηδ (hgood r (hmem r hr).1) (hgood _ (hmem r hr).2))
      (abs_nonneg (T.effectiveGain (r++[b]) Λ)))
    have hsub : (shallowCandidates Outer).image (fun r => r++[b]) ⊆ Outer := by
      intro v hv
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hv
      exact (hmem r hr).2
    have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun v hv hn => mul_nonneg (T.effectiveWeight_nonneg B v) (abs_nonneg (T.effectiveGain v Λ)))
    rw [Finset.sum_image (fun r hr s hs heq => List.append_cancel_right heq)] at hs
    have hs4 := mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 4)
    rw [Finset.mul_sum] at hs4
    have hid : (∑ r ∈ shallowCandidates Outer,(4*T.effectiveWeight B (r++[b]))*|T.effectiveGain (r++[b]) Λ|)=
        ∑ r ∈ shallowCandidates Outer,4*(T.effectiveWeight B (r++[b])*|T.effectiveGain (r++[b]) Λ|) := by
      apply Finset.sum_congr rfl
      intro r hr
      ring
    rw [hid] at hm
    exact hm.trans hs4
  have heq : (∑ r ∈ shallowCandidates Outer,T.effectiveWeight B r*fallbackGain T Λ r)=
      (∑ r ∈ shallowCandidates Outer,T.effectiveWeight B r*|T.effectiveGain r Λ|)+
      (∑ r ∈ shallowCandidates Outer,T.effectiveWeight B r*|T.effectiveGain (r++[false]) Λ|)+
      (∑ r ∈ shallowCandidates Outer,T.effectiveWeight B r*|T.effectiveGain (r++[true]) Λ|) := by
    simp only [fallbackGain,mul_add,Finset.sum_add_distrib]
  rw [heq]
  linarith only [hroot,hchild false,hchild true]

end
end SilverAudit.Tiles
