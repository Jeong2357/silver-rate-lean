-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CutPlanCost

namespace SilverAudit.Tiles
open Bands SignedIntervals
noncomputable section
set_option maxHeartbeats 6000000

theorem score_bound_of_exponential (Λ Q score : ℝ) (hΛ : 2 ≤ Λ) (hQ : 0<Q)
    (h : ((Λ-1)/Q^2)*Real.exp score ≤ 1/(2*Λ)) :
    score ≤ 2*max (Real.log Q-Real.log Λ) 0 := by
  have hΛpos : 0<Λ := by linarith
  have hcross : ((Λ-1)*Real.exp score)*(2*Λ) ≤ Q^2 := by
    have h' : ((Λ-1)*Real.exp score)/Q^2 ≤ 1/(2*Λ) := by convert h using 1 <;> ring
    have hc := (div_le_div_iff₀ (sq_pos_of_pos hQ) (by positivity : 0<2*Λ)).mp h'
    simpa only [one_mul] using hc
  have hscale : Λ^2 ≤ (Λ-1)*(2*Λ) := by nlinarith
  have hmult := mul_le_mul_of_nonneg_right hscale (Real.exp_pos score).le
  have hratio : Real.exp score ≤ (Q/Λ)^2 := by
    rw [div_pow]
    apply (le_div_iff₀ (sq_pos_of_pos hΛpos)).mpr
    nlinarith only [hcross,hmult]
  have hlog := Real.log_le_log (Real.exp_pos score) hratio
  rw [Real.log_exp,Real.log_pow,Real.log_div hQ.ne' hΛpos.ne'] at hlog
  exact hlog.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))

/-- The paper's cut parity bound for every literal finite disjoint pair
plan. The upper error is the actual worstCase of the same full schedule. -/
theorem planned_chain_score_bound (T : ScheduleTree) (u Λ C cstar : ℝ)
    (front : List CutBlock) (pairs : List (PlannedPair T u Λ C cstar))
    (hfront : ∀ I ∈ front,2<T.vertexValue I.pivot) (tail : List ℝ) (hΛ : 2 ≤ Λ)
    (herror : Problem.worstCase ((front++pairs.flatMap PlannedPair.blocks).flatMap (CutBlock.steps T)++tail) ≤
      ENNReal.ofReal (1/(2*Λ))) :
    (pairs.map PlannedPair.score).sum ≤
      2*max (Real.log (blockCutCost T (front++pairs.flatMap PlannedPair.blocks) tail Λ)-Real.log Λ) 0 := by
  have hpos := blockCutCost_positive T (front++pairs.flatMap PlannedPair.blocks) tail Λ
    (by linarith) (planned_blocks_above front pairs hfront)
  have hbound := (planned_chain_exponential_lower T u Λ C cstar front pairs hfront tail (by linarith)).trans herror
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_ofReal (mul_nonneg (div_nonneg (by linarith) (sq_nonneg _)) (Real.exp_pos _).le),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/(2*Λ))] at hreal
  exact score_bound_of_exponential Λ _ _ hΛ hpos hreal

end
end SilverAudit.Tiles
