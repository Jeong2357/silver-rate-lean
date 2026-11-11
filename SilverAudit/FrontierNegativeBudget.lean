-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GoodPathContraction

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 3600000

theorem gapMassDeficit_append (L R : List (List ℝ)) (B Λ : ℝ) (hR : R ≠ []) :
    gapMassDeficit (L++R) B Λ=gapMassDeficit L B 0+gapMassDeficit R B Λ := by
  induction L with
  | nil => simp [gapMassDeficit]
  | cons gap rest ih =>
    have hrest : rest++R ≠ [] := List.append_ne_nil_of_right_ne_nil rest hR
    rw [List.cons_append,gapMassDeficit,gapMassDeficit,ih]
    have hterm : terminalPadding (rest++R) Λ=0 := by unfold terminalPadding; rw [if_neg hrest]
    have hzero : terminalPadding rest 0=0 := by unfold terminalPadding; split_ifs <;> rfl
    rw [hterm,hzero]
    ring

def ScheduleTree.frontierNegativeTerm (T : ScheduleTree) (p : List Bool) (B Λ : ℝ) : ℝ :=
  Real.log ((positiveMass (T.descend p).schedule+B+terminalPathPadding p Λ)/
    (prefixMax (T.descend p).schedule+B+terminalPathPadding p Λ))

theorem ScheduleTree.frontierNegativeTerm_nonneg (T : ScheduleTree) (p : List Bool) (B Λ : ℝ)
    (hB : 0<B) (hΛ : 0 ≤ Λ) : 0 ≤ T.frontierNegativeTerm p B Λ := by
  have hden : 0<prefixMax (T.descend p).schedule+B+terminalPathPadding p Λ := by
    linarith [prefixMax_nonneg (T.descend p).schedule,terminalPathPadding_nonneg p Λ hΛ]
  apply Real.log_nonneg
  apply (one_le_div hden).mpr
  linarith [prefixMax_le_positiveMass (T.descend p).schedule]

/-- Exact frontier expression of the actual signed-to-positive mass
deficit, with terminal intervals retaining their literal terminal padding. -/
theorem ScheduleTree.frontier_negative_sum (T : ScheduleTree) (θ B Λ : ℝ) :
    (∑ p ∈ T.frontierPaths θ,T.frontierNegativeTerm p B Λ)=gapMassDeficit (T.thresholdGaps θ) B Λ := by
  induction T generalizing Λ with
  | leaf xs => simp [ScheduleTree.frontierPaths,ScheduleTree.frontierNegativeTerm,ScheduleTree.descend,
      ScheduleTree.thresholdGaps,gapMassDeficit,terminalPadding,terminalPathPadding,ScheduleTree.schedule]
  | node left q right ihL ihR =>
    by_cases hq : θ<q
    · rw [ScheduleTree.frontierPaths,if_pos hq,ScheduleTree.thresholdGaps,if_pos hq,
        Finset.sum_union (cons_false_true_images_disjoint _ _),
        Finset.sum_image (fun p hp q hq heq => (List.cons.inj heq).2),
        Finset.sum_image (fun p hp q hq heq => (List.cons.inj heq).2),
        gapMassDeficit_append _ _ B Λ (right.thresholdGaps_nonempty θ)]
      have hleft : (∑ p ∈ left.frontierPaths θ,(ScheduleTree.node left q right).frontierNegativeTerm (false::p) B Λ)=
          ∑ p ∈ left.frontierPaths θ,left.frontierNegativeTerm p B 0 := by
        apply Finset.sum_congr rfl
        intro p hp
        simp only [ScheduleTree.frontierNegativeTerm,ScheduleTree.descend,terminalPathPadding_cons_false,terminalPathPadding_zero]
      have hright : (∑ p ∈ right.frontierPaths θ,(ScheduleTree.node left q right).frontierNegativeTerm (true::p) B Λ)=
          ∑ p ∈ right.frontierPaths θ,right.frontierNegativeTerm p B Λ := by
        apply Finset.sum_congr rfl
        intro p hp
        simp only [ScheduleTree.frontierNegativeTerm,ScheduleTree.descend,terminalPathPadding_cons_true]
      rw [hleft,hright,ihL,ihR]
    · rw [ScheduleTree.frontierPaths,if_neg hq,ScheduleTree.thresholdGaps,if_neg hq]
      simp [ScheduleTree.frontierNegativeTerm,ScheduleTree.descend_nil,gapMassDeficit,terminalPadding,
        terminalPathPadding,ScheduleTree.schedule]

theorem cartesian_frontier_negative_eq (xs : List ℝ) (B Λ y : ℝ) (hB : 0 ≤ B) :
    (∑ p ∈ (cartesianTree xs).frontierPaths (B+Real.exp y),(cartesianTree xs).frontierNegativeTerm p B Λ)=
      effectiveMassDeficit xs.length (fun j => xs[j.val]) B Λ y := by
  rw [ScheduleTree.frontier_negative_sum,cartesianTree_rank_cut xs (B+Real.exp y) (by linarith [Real.exp_pos y])]
  rfl

end
end SilverAudit.Bands
