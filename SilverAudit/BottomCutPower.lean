-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ThresholdPowerCrude

namespace SilverAudit.Bands
open Capacity SignedIntervals Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 3600000

def bottomPowerError (D : CounterexampleRanks) (ξ : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-((1-ξ)/2)*Real.log (rankW D k/((D.sequence.schedules k).length : ℝ)))

theorem bottomPowerError_zero (D : CounterexampleRanks) (ξ : ℝ) (hξ : ξ<1) :
    Tendsto (bottomPowerError D ξ) atTop (𝓝 0) := by
  have hl := Real.tendsto_log_atTop.comp (rankW_div_length_tendsto D)
  have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hl.const_mul_atTop (by linarith : 0 < (1-ξ)/2))
  change Tendsto (fun k => Real.exp (-((1-ξ)/2)*Real.log (rankW D k/((D.sequence.schedules k).length : ℝ)))) atTop (𝓝 0)
  simpa only [Function.comp_def,neg_mul] using hh

/-- The bottom cut's literal signed potential is o(W), uniformly over all
the boundary locations allowed by the dyadic construction. -/
theorem counterexample_bottom_cut_power (D : CounterexampleRanks) (ξ : ℝ)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ<1) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ k in atTop,∀ x ∈ Icc (bandBottomScale D k) (2*(1+ξ)*bandBottomScale D k),
      rankPaddedPotential (D.sequence.schedules k).length (fun j => (D.sequence.schedules k)[j.val])
        (strictRankCount (D.sequence.schedules k).length (fun j => (D.sequence.schedules k)[j.val]) (Real.exp x))
        1 (counterPadding D.sequence k) ≤ ε*rankW D k := by
  let C := (2:ℝ)^(1-Silver.nu)+3
  have hC : 0<C := by dsimp [C]; positivity
  filter_upwards [rankHeight_eventually_positive D,
    (bandBottomScale_tendsto D).eventually_gt_atTop (Real.log 2),
    (bottomPowerError_zero D ξ hξ1).eventually_lt_const (div_pos hε hC)] with k hh hy he
  let xs := D.sequence.schedules k
  let n := xs.length
  let h : Fin n → ℝ := fun j => xs[j.val]
  let W := rankW D k
  let Λ := counterPadding D.sequence k
  have hn : 0<n := Nat.zero_lt_of_lt (D.rank k).isLt
  have hn0 : 0<(n : ℝ) := by exact_mod_cast hn
  have hW : 0<W := mul_pos (by positivity) (Real.rpow_pos_of_pos hh _)
  have hΛ : 0 ≤ Λ := by linarith [D.padding_large k]
  have hr : 0<W/(n : ℝ) := div_pos hW hn0
  intro x hx
  have hxlog : Real.log 2<x := hy.trans_le hx.1
  have hθ : 2<Real.exp x := by
    calc
      _ = Real.exp (Real.log 2) := (Real.exp_log (by norm_num : (0:ℝ)<2)).symm
      _ < _ := Real.exp_lt_exp.mpr hxlog
  let K := strictRankCount n h (Real.exp x)
  have hT := strictRankCount_prefix n h (Real.exp x)
  have hP := threshold_power_crude n K h (Real.exp x) Λ hn hθ hΛ hT
  have hterminal : Λ^Silver.nu=(n : ℝ) := terminal_power_eq_length D k
  have heq : (n : ℝ)*Real.exp ((1+ξ)/2*Real.log (W/(n : ℝ)))=
      W*bottomPowerError D ξ k := by
    have hid : (1+ξ)/2*Real.log (W/(n : ℝ))=
        Real.log (W/(n : ℝ))+(-((1-ξ)/2)*Real.log (W/(n : ℝ))) := by ring
    rw [hid,Real.exp_add,Real.exp_log hr]
    change (n : ℝ)*(W/(n : ℝ)*Real.exp (-((1-ξ)/2)*Real.log (W/(n : ℝ)))) =
      W*Real.exp (-((1-ξ)/2)*Real.log (W/(n : ℝ)))
    field_simp
    <;> ring
  have hbound : (n : ℝ)*(Real.exp x)^Silver.nu ≤ W*bottomPowerError D ξ k := by
    rw [← Real.exp_mul]
    calc
      _ ≤ (n : ℝ)*Real.exp ((1+ξ)/2*Real.log (W/(n : ℝ))) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hn0.le
        have hx' := hx.2
        change x ≤ 2*(1+ξ)*(Real.log (W/(n : ℝ))/(4*Silver.nu)) at hx'
        have hm := mul_le_mul_of_nonneg_right hx' Silver.nu_positive.le
        have heq' : 2*(1+ξ)*(Real.log (W/(n : ℝ))/(4*Silver.nu))*Silver.nu=
            (1+ξ)/2*Real.log (W/(n : ℝ)) := by field_simp [ne_of_gt Silver.nu_positive]; ring
        rwa [heq'] at hm
      _ = _ := heq
  have hθpow : 1 ≤ (Real.exp x)^Silver.nu := Real.one_le_rpow (by linarith) Silver.nu_positive.le
  have hnweight : (n : ℝ) ≤ (n : ℝ)*(Real.exp x)^Silver.nu := by nlinarith
  have hPC : rankPaddedPotential n h K 1 Λ ≤ C*((n : ℝ)*(Real.exp x)^Silver.nu) := by
    rw [hterminal] at hP
    dsimp only [C]
    nlinarith only [hP,hnweight]
  have herror : C*(W*bottomPowerError D ξ k) ≤ ε*W := by
    have hm := mul_le_mul_of_nonneg_left he.le hC.le
    have hm' : C*bottomPowerError D ξ k ≤ ε := by
      calc
        _ ≤ C*(ε/C) := hm
        _ = ε := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right hm' hW.le]
  exact hPC.trans ((mul_le_mul_of_nonneg_left hbound hC.le).trans herror)

end
end SilverAudit.Bands
