-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ActiveCutPairs

namespace SilverAudit.Tiles
open Bands SignedIntervals
noncomputable section
set_option maxHeartbeats 6200000

def fallbackGain (T : ScheduleTree) (Λ : ℝ) (r : List Bool) : ℝ :=
  |T.effectiveGain r Λ|+|T.effectiveGain (r++[false]) Λ|+|T.effectiveGain (r++[true]) Λ|

theorem active_debt_sum (T : ScheduleTree) (θ : ℝ) (keep : CutBlock → CutBlock → Prop) :
    (∑ p ∈ activeCutPairs T θ keep,8*drawdown (T.descend p.1.gap).schedule/T.vertexValue p.1.pivot)=
      8*∑ v ∈ activeStartVertices T θ keep,drawdown (T.descend v).schedule/T.vertexValue (followingExterior v) := by
  classical
  rw [active_start_sum T θ keep (fun v => drawdown (T.descend v).schedule/T.vertexValue (followingExterior v)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hI := (consecutivePairs_members (cutBlocks T θ) p (activeCutPairs_mem T θ keep p hp).1).1
  rw [cutBlocks_following T θ p.1 hI]
  ring

theorem active_fallback_sum (T : ScheduleTree) (θ u Λ C : ℝ) (keep : CutBlock → CutBlock → Prop) :
    (∑ p ∈ activeCutPairs T θ keep,fallbackPenalty T p.2.gap u Λ C)=
      (C/u)*(activeCutPairs T θ keep).card+C*∑ v ∈ activeNextVertices T θ keep,fallbackGain T Λ v := by
  classical
  rw [active_next_sum T θ keep (fallbackGain T Λ)]
  unfold fallbackPenalty
  rw [Finset.sum_add_distrib,Finset.sum_const,← Finset.mul_sum]
  simp only [fallbackGain,nsmul_eq_mul]
  ring

theorem active_positive_score_bound (T : ScheduleTree) (θ u Λ C cstar : ℝ)
    (hθ : 2 ≤ θ) (hu : 0<u) (hC : 0 ≤ C) (keep : CutBlock → CutBlock → Prop) :
    (∑ v ∈ activeStartVertices T θ keep,max (completeScore T v (tileDepth u) Λ cstar) 0) ≤
      adjacentPositiveScore keep (pairScore T u Λ C cstar) (cutBlocks T θ)+
        8*(∑ v ∈ activeStartVertices T θ keep,drawdown (T.descend v).schedule/T.vertexValue (followingExterior v))+
        (C/u)*(activeCutPairs T θ keep).card+
        C*∑ v ∈ activeNextVertices T θ keep,fallbackGain T Λ v := by
  classical
  have hpoint : ∀ p ∈ activeCutPairs T θ keep,
      max (completeScore T p.1.gap (tileDepth u) Λ cstar) 0 ≤
        max (pairScore T u Λ C cstar p.1 p.2) 0+
          (8*drawdown (T.descend p.1.gap).schedule/T.vertexValue p.1.pivot+
            fallbackPenalty T p.2.gap u Λ C) := by
    intro p hp
    have hI := (consecutivePairs_members (cutBlocks T θ) p (activeCutPairs_mem T θ keep p hp).1).1
    have hh : 0<T.vertexValue p.1.pivot := lt_of_lt_of_le (by norm_num) (hθ.trans (cutBlocks_pivots_above T θ p.1 hI).le)
    have hd : 0 ≤ 8*drawdown (T.descend p.1.gap).schedule/T.vertexValue p.1.pivot :=
      div_nonneg (mul_nonneg (by norm_num) (drawdown_nonneg _)) hh.le
    have hf : 0 ≤ fallbackPenalty T p.2.gap u Λ C := by
      unfold fallbackPenalty
      positivity
    apply max_le
    · have hx := le_max_left (pairScore T u Λ C cstar p.1 p.2) 0
      unfold pairScore at hx ⊢
      linarith only [hx]
    · linarith only [hd,hf,le_max_right (pairScore T u Λ C cstar p.1 p.2) 0]
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,active_pair_score_sum,
    active_debt_sum,active_fallback_sum] at hsum
  rw [active_start_sum T θ keep (fun v => max (completeScore T v (tileDepth u) Λ cstar) 0)]
  linarith only [hsum]

end
end SilverAudit.Tiles
