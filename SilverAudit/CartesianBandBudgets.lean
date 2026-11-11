-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.FullBandGain

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 3000000

theorem ScheduleTree.band_gain_eq (T : ScheduleTree) (hT : T.Cartesian) (L H B Λ : ℝ)
    (hB : 0 < B) (hΛ : 0 ≤ Λ)
    (hstep : ∀ p ∈ T.vertexLogBand L H,B < T.vertexValue p) :
    (∑ p ∈ T.vertexLogBand L H,T.effectiveWeight B p*T.splitGain p B Λ)=
      ∑ i ∈ logRankWindow T.schedule.length (fun j => T.schedule[j.val]) L H,
        rankPaddedWeight T.schedule.length (fun j => T.schedule[j.val]) i.val B*
          rankPaddedGain T.schedule.length (fun j => T.schedule[j.val]) i.val B Λ := by
  rw [← T.sum_vertexLogBand_rank hT L H (fun K =>
    rankPaddedWeight T.schedule.length (fun j => T.schedule[j.val]) K B*
      rankPaddedGain T.schedule.length (fun j => T.schedule[j.val]) K B Λ)]
  apply Finset.sum_congr rfl
  intro p hp
  have hv := (Finset.mem_filter.mp hp).1
  rw [T.ranked_weight hT p hv B (hstep p hp),T.rank_gain_eq hT p hv B Λ hB hΛ (hstep p hp)]

theorem ScheduleTree.band_excess_eq (T : ScheduleTree) (hT : T.Cartesian) (L H B Λ : ℝ)
    (hB : 0 < B) (hΛ : 0 ≤ Λ)
    (hstep : ∀ p ∈ T.vertexLogBand L H,B < T.vertexValue p) :
    (∑ p ∈ T.vertexLogBand L H,T.splitExcess p B Λ)=
      ∑ i ∈ logRankWindow T.schedule.length (fun j => T.schedule[j.val]) L H,
        rankPaddedExcess T.schedule.length (fun j => T.schedule[j.val]) i.val B Λ := by
  rw [← T.sum_vertexLogBand_rank hT L H (fun K =>
    rankPaddedExcess T.schedule.length (fun j => T.schedule[j.val]) K B Λ)]
  apply Finset.sum_congr rfl
  intro p hp
  exact (T.rank_excess_eq hT p (Finset.mem_filter.mp hp).1 B Λ hB hΛ (hstep p hp)).symm

/-- The previously audited full-band excess bound is exactly the bound on
actual Cartesian vertices used in the subsequent combinatorial estimates. -/
theorem ScheduleTree.band_excess_budget (T : ScheduleTree) (hT : T.Cartesian) (L H B Λ W u C : ℝ)
    (hB : 0 < B) (hΛ : 0 ≤ Λ)
    (hstep : ∀ p ∈ T.vertexLogBand L H,B < T.vertexValue p)
    (hfull : FullBandEstimates T.schedule.length (fun j => T.schedule[j.val]) L H B Λ W u C) :
    (∑ p ∈ T.vertexLogBand L H,T.splitExcess p B Λ) ≤ C*W := by
  rw [T.band_excess_eq hT L H B Λ hB hΛ hstep]
  exact hfull.2.1

end
end SilverAudit.Bands
