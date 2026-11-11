-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.EffectiveRankWeight
import SilverAudit.RankActualAbel

namespace SilverAudit.Bands
open Capacity SignedIntervals Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000

/-- The actual ranked cut carries a fixed positive fraction of W as its
initial logarithmic mass budget, along every constructed counterexample. -/
theorem counterexample_initial_energy (D : CounterexampleRanks) :
    ∀ᶠ k in atTop, (Silver.minimum/4)*rankW D k ≤
      rankPaddedPotential (D.sequence.schedules k).length (fun j => (D.sequence.schedules k)[j.val])
        (D.rank k).val (rankPad D k) (counterPadding D.sequence k)-
      Silver.coefficient*rankPaddedWeight (D.sequence.schedules k).length
        (fun j => (D.sequence.schedules k)[j.val]) (D.rank k).val (rankPad D k)*
      (rankPaddedLog (D.sequence.schedules k).length (fun j => (D.sequence.schedules k)[j.val])
        (D.rank k).val (rankPad D k) (counterPadding D.sequence k)-Real.log (counterPadding D.sequence k)) := by
  filter_upwards [rankHeight_eventually_positive D,
    (rankX_tendsto D).eventually_ge_atTop (max 1 (2*Real.log 2)),effective_rank_weight_retains_half D] with k hk hX hhalf
  have hXp : 0 < rankX D k := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) ((le_max_left _ _).trans hX)
  have he : Real.exp (rankX D k)=rankHeight D k := Real.exp_log hk
  have hB : 2 ≤ rankPad D k := by
    have hh := Real.exp_le_exp.mpr (show Real.log 2 ≤ rankX D k/2 by have := (le_max_right (1 : ℝ) (2*Real.log 2)).trans hX; linarith)
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hh
    exact hh
  have hstep : rankPad D k < rankHeight D k := by
    unfold rankPad
    rw [← he]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hε : 2*Silver.coefficient*D.epsilon ≤ Silver.minimum := by
    have hh := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) Silver.coefficient_positive)).mp D.epsilon_small
    nlinarith
  have hbudget := actual_rank_initial_energy (D.sequence.schedules k).length (D.rank k).val
    (fun j => (D.sequence.schedules k)[j.val]) (rankPad D k) (counterPadding D.sequence k) D.epsilon
    (D.rank k).isLt hB (by linarith [D.padding_large k]) hstep (D.log_cap k) hε
  have hm := mul_le_mul_of_nonneg_left hhalf (by linarith [Silver.minimum_positive] : 0 ≤ Silver.minimum/2)
  nlinarith

end
end SilverAudit.Bands
