-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CartesianPruning

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 3000000

theorem gapRefinementBudget_append (L R : List (List ℝ)) (B Λ : ℝ) (hR : R ≠ []) :
    gapRefinementBudget (L++R) B Λ=gapRefinementBudget L B 0+gapRefinementBudget R B Λ := by
  induction L with
  | nil => simp [gapRefinementBudget]
  | cons gap rest ih =>
    have hrest : rest++R ≠ [] := List.append_ne_nil_of_right_ne_nil rest hR
    rw [List.cons_append,gapRefinementBudget,gapRefinementBudget,ih]
    have hterm : terminalPadding (rest++R) Λ=0 := by unfold terminalPadding; rw [if_neg hrest]
    have hzero : terminalPadding rest 0=0 := by unfold terminalPadding; split_ifs <;> rfl
    rw [hterm,hzero]
    ring

theorem terminalPathPadding_zero (p : List Bool) : terminalPathPadding p 0=0 := by
  unfold terminalPathPadding
  split_ifs <;> rfl

theorem terminalPathPadding_cons_false (p : List Bool) (Λ : ℝ) : terminalPathPadding (false::p) Λ=0 := by
  simp [terminalPathPadding]

theorem terminalPathPadding_cons_true (p : List Bool) (Λ : ℝ) :
    terminalPathPadding (true::p) Λ=terminalPathPadding p Λ := by simp [terminalPathPadding]

def ScheduleTree.frontierRefinementTerm (T : ScheduleTree) (p : List Bool) (B Λ : ℝ) : ℝ :=
  gapRefinementDefect (T.descend p).schedule (terminalPathPadding p Λ)+
    arcMismatch (prefixMax (T.descend p).schedule) B (terminalPathPadding p Λ)

theorem ScheduleTree.frontierRefinementTerm_nonneg (T : ScheduleTree) (p : List Bool) (B Λ : ℝ) (hΛ : 0 ≤ Λ) :
    0 ≤ T.frontierRefinementTerm p B Λ :=
  add_nonneg (gapRefinementDefect_nonneg _ _ (terminalPathPadding_nonneg p Λ hΛ)) (arcMismatch_nonneg _ _ _)

/-- Exact sum of actual gap refinement budgets over all actual frontier paths.
Repeated equal gap schedules retain their multiplicity through distinct paths. -/
theorem ScheduleTree.frontier_refinement_sum (T : ScheduleTree) (θ B Λ : ℝ) :
    (∑ p ∈ T.frontierPaths θ,T.frontierRefinementTerm p B Λ)=gapRefinementBudget (T.thresholdGaps θ) B Λ := by
  induction T generalizing Λ with
  | leaf xs => simp [frontierPaths,frontierRefinementTerm,descend,thresholdGaps,gapRefinementBudget,terminalPadding,terminalPathPadding,ScheduleTree.schedule]
  | node left q right ihL ihR =>
    by_cases hq : θ<q
    · rw [frontierPaths,if_pos hq,thresholdGaps,if_pos hq,
        Finset.sum_union (cons_false_true_images_disjoint _ _),
        Finset.sum_image (fun p hp q hq heq => (List.cons.inj heq).2),
        Finset.sum_image (fun p hp q hq heq => (List.cons.inj heq).2),
        gapRefinementBudget_append _ _ B Λ (right.thresholdGaps_nonempty θ)]
      have hleft : (∑ p ∈ left.frontierPaths θ,(ScheduleTree.node left q right).frontierRefinementTerm (false::p) B Λ)=
          ∑ p ∈ left.frontierPaths θ,left.frontierRefinementTerm p B 0 := by
        apply Finset.sum_congr rfl
        intro p hp
        simp only [frontierRefinementTerm,descend,terminalPathPadding_cons_false,terminalPathPadding_zero]
      have hright : (∑ p ∈ right.frontierPaths θ,(ScheduleTree.node left q right).frontierRefinementTerm (true::p) B Λ)=
          ∑ p ∈ right.frontierPaths θ,right.frontierRefinementTerm p B Λ := by
        apply Finset.sum_congr rfl
        intro p hp
        simp only [frontierRefinementTerm,descend,terminalPathPadding_cons_true]
      rw [hleft,hright,ihL,ihR]
    · rw [frontierPaths,if_neg hq,thresholdGaps,if_neg hq]
      simp only [Finset.sum_singleton,frontierRefinementTerm,descend,gapRefinementBudget,terminalPadding,terminalPathPadding]
      simp [ScheduleTree.schedule]

end
end SilverAudit.Bands
