-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RankInitialEnergy

namespace SilverAudit.Bands
open Capacity SignedIntervals Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000

def rankHeight (D : CounterexampleRanks) (k : ℕ) : ℝ :=
  rankedValue (D.sequence.schedules k).length (fun j => (D.sequence.schedules k)[j.val]) (D.rank k)

def rankPad (D : CounterexampleRanks) (k : ℕ) : ℝ := Real.exp (rankX D k/2)

theorem rankHeight_eventually_positive (D : CounterexampleRanks) : ∀ᶠ k in atTop, 0 < rankHeight D k := by
  filter_upwards [(rankX_tendsto D).eventually_gt_atTop 0] with k hk
  by_contra hn
  have hz : rankHeight D k=0 := le_antisymm (le_of_not_gt hn) (rankedValue_nonnegative _ _ _)
  change 0 < Real.log (rankHeight D k) at hk
  rw [hz,Real.log_zero] at hk
  exact lt_irrefl _ hk

theorem rankHeight_tendsto (D : CounterexampleRanks) : Tendsto (rankHeight D) atTop atTop := by
  have hh := Real.tendsto_exp_atTop.comp (rankX_tendsto D)
  apply hh.congr'
  filter_upwards [rankHeight_eventually_positive D] with k hk
  exact Real.exp_log hk

theorem rankPad_ratio_zero (D : CounterexampleRanks) :
    Tendsto (fun k => rankPad D k/rankHeight D k) atTop (𝓝 0) := by
  have hhalf := (rankX_tendsto D).atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp hhalf
  apply ht.congr'
  filter_upwards [rankHeight_eventually_positive D] with k hk
  have he : Real.exp (rankX D k)=rankHeight D k := Real.exp_log hk
  unfold rankPad
  rw [← he,← Real.exp_sub]
  exact congrArg Real.exp (show -(rankX D k/2)=rankX D k/2-rankX D k by ring)

theorem effective_rank_power_ratio (D : CounterexampleRanks) :
    Tendsto (fun k => ((rankHeight D k-rankPad D k)/rankHeight D k)^Silver.nu) atTop (𝓝 1) := by
  have hh : Tendsto (fun k => (rankHeight D k-rankPad D k)/rankHeight D k) atTop (𝓝 1) := by
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub (rankPad_ratio_zero D)
    simp only [sub_zero] at ht
    apply ht.congr'
    filter_upwards [rankHeight_eventually_positive D] with k hk
    field_simp
  have ht := hh.rpow (tendsto_const_nhds (x := Silver.nu)) (Or.inl (by norm_num : (1 : ℝ) ≠ 0))
  simpa only [Real.one_rpow] using ht

/-- The weighted effective pivot retains asymptotically the entire W budget. -/
theorem effective_rank_weight_retains_half (D : CounterexampleRanks) :
    ∀ᶠ k in atTop, rankW D k/2 ≤
      (((D.rank k).val : ℝ)+1)*rankPaddedWeight (D.sequence.schedules k).length
        (fun j => (D.sequence.schedules k)[j.val]) (D.rank k).val (rankPad D k) := by
  filter_upwards [rankHeight_eventually_positive D,
    (rankX_tendsto D).eventually_gt_atTop 0,
    (effective_rank_power_ratio D).eventually_const_lt (by norm_num : (1/2 : ℝ) < 1)] with k hk hX hratio
  have he : Real.exp (rankX D k)=rankHeight D k := Real.exp_log hk
  have hpad : rankPad D k < rankHeight D k := by
    unfold rankPad
    rw [← he]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hdiff : 0 < rankHeight D k-rankPad D k := sub_pos.mpr hpad
  rw [Real.div_rpow hdiff.le hk.le] at hratio
  have hp := (lt_div_iff₀ (Real.rpow_pos_of_pos hk Silver.nu)).mp hratio
  change (((D.rank k).val : ℝ)+1)*(rankHeight D k)^Silver.nu/2 ≤
    (((D.rank k).val : ℝ)+1)*(rankAt (D.sequence.schedules k).length
      (rankedValue (D.sequence.schedules k).length (fun j => (D.sequence.schedules k)[j.val])) (D.rank k).val-rankPad D k)^Silver.nu
  rw [rankAt,dif_pos (D.rank k).isLt]
  have hm := mul_le_mul_of_nonneg_left hp.le (by positivity : 0 ≤ ((D.rank k).val : ℝ)+1)
  dsimp only [rankHeight] at hm ⊢
  convert! hm using 1 <;> ring

end
end SilverAudit.Bands
