-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.BandScaleConditions

namespace SilverAudit.Bands
open Capacity SignedIntervals Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 2400000

theorem uniform_band_conditions (D : CounterexampleRanks) (α β c1 η : ℝ)
    (hc1 : 0 < c1) (hc1α : c1 < α) (hαβ : α ≤ β) (hη : 0 < η) (hη1 : η < 1) :
    ∃ F : ℝ,0 < F ∧ ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ᶠ k in atTop,
      0 < rankW D k ∧ (counterPadding D.sequence k)^Silver.nu ≤ rankW D k ∧
      Problem.worstCase (D.sequence.schedules k) ≤ ENNReal.ofReal (1/(2*counterPadding D.sequence k)) ∧
      ∀ u : ℝ,u0 ≤ u → β*u ≤ (1-η)*rankX D k →
        2 ≤ Real.exp (c1*u) ∧
        (∀ s : ℝ,0 ≤ s → ArcCost.phi s ≤ (1+F/u)*(s+Real.exp (c1*u))) ∧
        ∀ x ∈ Icc (α*u) (β*u),
          2*Real.exp (c1*u) ≤ Real.exp x ∧ Real.exp x ≤ counterPadding D.sequence k ∧
          Real.exp x < rankHeight D k ∧
          Real.log (Real.exp x-Real.exp (c1*u)) ∈ Icc (α*u-Real.log 2) (β*u) := by
  obtain ⟨F,hF,u0,hu0,hscale⟩ := band_scale_conditions α c1 hc1 hc1α
  refine ⟨F,hF,u0,hu0,?_⟩
  filter_upwards [rankHeight_eventually_positive D,(rankX_tendsto D).eventually_gt_atTop 0,
    (terminal_power_div_W_zero D).eventually_lt_const (by norm_num : (0 : ℝ) < 1),
    (counterPadding_error_zero D.sequence).eventually_lt_const (by norm_num : (0 : ℝ) < 1/2),
    proportional_rank_margin_below_padding D η hη hη1] with k hh hX ht he hmargin
  have hW : 0 < rankW D k := mul_pos (by positivity) (Real.rpow_pos_of_pos hh _)
  have hterminal := (div_lt_one hW).mp ht
  have hpad := D.padding_large k
  have hpad0 : 0 < counterPadding D.sequence k := by linarith
  have hR : (Problem.worstCase (D.sequence.schedules k)).toReal ≤ 1/(2*counterPadding D.sequence k) :=
    (le_div_iff₀ (by linarith : 0 < 2*counterPadding D.sequence k)).mpr (by nlinarith)
  have herr : Problem.worstCase (D.sequence.schedules k) ≤ ENNReal.ofReal (1/(2*counterPadding D.sequence k)) := by
    rw [← ENNReal.ofReal_toReal (D.sequence.finite_error k)]
    exact ENNReal.ofReal_le_ofReal hR
  refine ⟨hW,hterminal.le,herr,fun u hu humargin => ?_⟩
  have hs := hscale u hu
  refine ⟨hs.1,hs.2.2,fun x hx => ?_⟩
  have hexp : 2*Real.exp (c1*u) ≤ Real.exp x := hs.2.1.trans (Real.exp_le_exp.mpr hx.1)
  have hxmargin : x ≤ (1-η)*rankX D k := hx.2.trans humargin
  have hθΛ := hmargin x hxmargin
  have heX : Real.exp (rankX D k)=rankHeight D k := Real.exp_log hh
  have hθheight : Real.exp x < rankHeight D k := by
    rw [← heX]
    apply Real.exp_lt_exp.mpr
    have hstrict : (1-η)*rankX D k < rankX D k := by nlinarith
    exact hxmargin.trans_lt hstrict
  have hy := effective_log_threshold_bounds x (Real.exp (c1*u)) (Real.exp_nonneg _) hexp
  refine ⟨hexp,hθΛ,hθheight,?_,?_⟩
  · linarith [hy.1,hx.1]
  · exact hy.2.trans hx.2

end
end SilverAudit.Bands
