-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ParityPairPlan

namespace SilverAudit.Tiles
open Bands SignedIntervals
noncomputable section
set_option maxHeartbeats 6200000

def actualCutCost (T : ScheduleTree) (θ Λ : ℝ) : ℝ :=
  blockCutCost T (cutBlocks T θ) (T.descend (rightmostFrontier T θ)).schedule Λ

/-- Literal threshold-cut parity estimate. The local construction
condition is supplied by the proved complete and shallow band lemmas;
the upper error concerns the original schedule, including every sign. -/
theorem actual_cut_parity_bound (T : ScheduleTree) (θ u Λ C cstar : ℝ)
    (hθ : 2 ≤ θ) (hΛ : 2 ≤ Λ) (keep : CutBlock → CutBlock → Prop)
    (hlocal : ∀ I ∈ cutBlocks T θ,∀ J ∈ cutBlocks T θ,
      keep I J → LocalPair T u Λ C cstar I J)
    (herror : Problem.worstCase T.schedule ≤ ENNReal.ofReal (1/(2*Λ))) (odd : Bool) :
    parityPositiveScore keep (pairScore T u Λ C cstar) (cutBlocks T θ) odd ≤
      2*max (Real.log (actualCutCost T θ Λ)-Real.log Λ) 0 := by
  have helig : ∀ I ∈ cutBlocks T θ,2<T.vertexValue I.pivot :=
    fun I hI => hθ.trans_lt (cutBlocks_pivots_above T θ I hI)
  obtain ⟨front,pairs,hplan,hfront,hscore⟩ := parity_plan_exists T u Λ C cstar keep _ odd helig hlocal
  have he : Problem.worstCase ((front++pairs.flatMap PlannedPair.blocks).flatMap (CutBlock.steps T)++
      (T.descend (rightmostFrontier T θ)).schedule) ≤ ENNReal.ofReal (1/(2*Λ)) := by
    rw [hplan,cutBlocks_schedule]
    exact herror
  have hb := planned_chain_score_bound T u Λ C cstar front pairs hfront _ hΛ he
  rw [hscore,hplan] at hb
  exact hb

def adjacentPositiveScore (keep : CutBlock → CutBlock → Prop) (score : CutBlock → CutBlock → ℝ) :
    List CutBlock → ℝ
  | [] => 0
  | [_] => 0
  | I::J::rest => by
      classical
      exact (if keep I J then max (score I J) 0 else 0)+adjacentPositiveScore keep score (J::rest)

theorem paired_scores_cover (keep : CutBlock → CutBlock → Prop) (score : CutBlock → CutBlock → ℝ)
    (Is : List CutBlock) :
    pairedPositiveScore keep score Is+pairedPositiveScore keep score Is.tail=adjacentPositiveScore keep score Is := by
  induction Is using List.twoStepInduction with
  | nil => simp only [pairedPositiveScore,List.tail_nil,adjacentPositiveScore,add_zero]
  | singleton I => simp only [pairedPositiveScore,List.tail_cons,adjacentPositiveScore,add_zero]
  | cons_cons I J Is ih ihOne =>
    rw [pairedPositiveScore,adjacentPositiveScore,← ihOne J]
    simp only [List.tail_cons]
    ring

theorem actual_cut_all_pairs_bound (T : ScheduleTree) (θ u Λ C cstar : ℝ)
    (hθ : 2 ≤ θ) (hΛ : 2 ≤ Λ) (keep : CutBlock → CutBlock → Prop)
    (hlocal : ∀ I ∈ cutBlocks T θ,∀ J ∈ cutBlocks T θ,
      keep I J → LocalPair T u Λ C cstar I J)
    (herror : Problem.worstCase T.schedule ≤ ENNReal.ofReal (1/(2*Λ))) :
    adjacentPositiveScore keep (pairScore T u Λ C cstar) (cutBlocks T θ) ≤
      4*max (Real.log (actualCutCost T θ Λ)-Real.log Λ) 0 := by
  have he := actual_cut_parity_bound T θ u Λ C cstar hθ hΛ keep hlocal herror false
  have ho := actual_cut_parity_bound T θ u Λ C cstar hθ hΛ keep hlocal herror true
  simp only [parityPositiveScore,Bool.false_eq_true,if_false,if_true] at he ho
  rw [← paired_scores_cover]
  linarith only [he,ho]

end
end SilverAudit.Tiles
