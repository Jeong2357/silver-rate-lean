-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TreeVertexSums

namespace SilverAudit.Bands
open SignedIntervals
noncomputable section
set_option maxHeartbeats 3400000

theorem ScheduleTree.paddedMass_root (T : ScheduleTree) (B Λ : ℝ) :
    T.paddedMass [] B Λ=prefixMax T.schedule+B+Λ := by
  simp only [paddedMass,descend_nil,terminalPathPadding,List.all_nil,id_eq,if_true]

theorem ScheduleTree.splitGain_root (left right : ScheduleTree) (q B Λ : ℝ) :
    (ScheduleTree.node left q right).splitGain [] B Λ=
      Silver.gain (prefixMax left.schedule+B) (prefixMax right.schedule+B+Λ) (q-B)
        (prefixMax (left.schedule++q::right.schedule)+B+Λ) := by
  simp only [splitGain,List.nil_append,paddedMass_left,paddedMass_right,paddedMass_root,vertexValue,add_zero,ScheduleTree.schedule]

theorem AncestorClosedMark.unselected {T : ScheduleTree} {keep : List Bool → Bool} {path : List Bool}
    (hc : AncestorClosedMark T keep path) (hroot : keep path ≠ true) :
    ∀ p ∈ T.vertexPaths,keep (path++p)=false := by
  intro p hp
  apply Bool.eq_false_of_not_eq_true
  intro hs
  have hh := hc [] p hp (by simpa using hs)
  exact hroot (by simpa using hh)

/-- Exact telescoping of all actual local gains on any ancestor-closed cut. -/
theorem ScheduleTree.cutLogState_telescoping (T : ScheduleTree) (keep : List Bool → Bool) (path : List Bool) (B Λ : ℝ)
    (hB : 0 < B) (hΛ : 0 ≤ Λ) (hc : AncestorClosedMark T keep path) (ha : MarkedAbove T keep path B) :
    T.cutLogState keep path B Λ=Real.log (T.paddedMass [] B Λ)-
      ∑ p ∈ T.vertexPaths,if keep (path++p) then T.splitGain p B Λ else 0 := by
  induction T generalizing path Λ with
  | leaf xs => simp only [cutLogState,paddedMass_root,vertexPaths,Finset.sum_empty,sub_zero,ScheduleTree.schedule]
  | node left q right ihL ihR =>
    by_cases hroot : keep path=true
    · have hq : B<q := ha [] (root_mem left right q) (by simpa using hroot)
      have hgain := split_gain_logs (prefixMax left.schedule+B) (prefixMax right.schedule+B+Λ) (q-B)
        (prefixMax (left.schedule++q::right.schedule)+B+Λ)
        (by linarith [prefixMax_nonneg left.schedule]) (by linarith [prefixMax_nonneg right.schedule])
        (sub_pos.mpr hq) (by linarith [prefixMax_nonneg (left.schedule++q::right.schedule)])
      rw [cutLogState,if_pos hroot,ihL _ 0 le_rfl hc.left ha.left,ihR _ Λ hΛ hc.right ha.right,sum_vertices]
      simp only [List.append_nil,hroot,if_true,splitGain_left,splitGain_right,paddedMass_root,add_zero]
      have hleftSum : (∑ p ∈ left.vertexPaths,if keep ((path++[false])++p) then left.splitGain p B 0 else 0)=
          ∑ p ∈ left.vertexPaths,if keep (path++false::p) then left.splitGain p B 0 else 0 := by
        simp only [List.append_assoc,List.singleton_append]
      have hrightSum : (∑ p ∈ right.vertexPaths,if keep ((path++[true])++p) then right.splitGain p B Λ else 0)=
          ∑ p ∈ right.vertexPaths,if keep (path++true::p) then right.splitGain p B Λ else 0 := by
        simp only [List.append_assoc,List.singleton_append]
      rw [hleftSum,hrightSum,splitGain_root,hgain]
      simp only [ScheduleTree.schedule]
      ring
    · have hzero : (∑ p ∈ (ScheduleTree.node left q right).vertexPaths,
          if keep (path++p) then (ScheduleTree.node left q right).splitGain p B Λ else 0)=0 := by
        apply Finset.sum_eq_zero
        intro p hp
        rw [hc.unselected hroot p hp]
        rfl
      rw [cutLogState,if_neg hroot,hzero,sub_zero,paddedMass_root]

/-- Exact telescoping of all actual signed power decreases on the same cut. -/
theorem ScheduleTree.cutPotentialState_telescoping (T : ScheduleTree) (keep : List Bool → Bool)
    (path : List Bool) (B Λ : ℝ) (hc : AncestorClosedMark T keep path) :
    T.cutPotentialState keep path B Λ=(T.paddedMass [] B Λ)^Silver.nu-
      ∑ p ∈ T.vertexPaths,if keep (path++p) then T.splitDrop p B Λ else 0 := by
  induction T generalizing path Λ with
  | leaf xs => simp only [cutPotentialState,paddedMass_root,vertexPaths,Finset.sum_empty,sub_zero,ScheduleTree.schedule]
  | node left q right ihL ihR =>
    by_cases hroot : keep path=true
    · rw [cutPotentialState,if_pos hroot,ihL _ 0 hc.left,ihR _ Λ hc.right,sum_vertices]
      simp only [List.append_nil,hroot,if_true,splitDrop_left,splitDrop_right]
      simp only [List.append_assoc,List.singleton_append]
      unfold splitDrop
      simp only [List.nil_append,paddedMass_left,paddedMass_right,paddedMass_root,add_zero,ScheduleTree.schedule]
      ring
    · have hzero : (∑ p ∈ (ScheduleTree.node left q right).vertexPaths,
          if keep (path++p) then (ScheduleTree.node left q right).splitDrop p B Λ else 0)=0 := by
        apply Finset.sum_eq_zero
        intro p hp
        rw [hc.unselected hroot p hp]
        rfl
      rw [cutPotentialState,if_neg hroot,hzero,sub_zero,paddedMass_root]

end
end SilverAudit.Bands
