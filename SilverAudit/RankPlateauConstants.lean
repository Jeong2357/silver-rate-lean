-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RankPlateauBarrier

namespace SilverAudit.Bands
open Filter Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000

theorem rank_plateau_constants (C c : ℝ) (hC : 0 < C) (hc : 0 < c) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∃ c0 : ℝ, 0 < c0 ∧ c0 ≤ Silver.nu/4 ∧
      (2+Problem.silverExponent/(Problem.silverExponent-1))^Silver.nu*κ^(1-Silver.nu) ≤ c/16 ∧
      Silver.coefficient*C*c0 ≤ c/16 := by
  let S := (2+Problem.silverExponent/(Problem.silverExponent-1))^Silver.nu
  have hS : 0 < S := by
    have hp1 := silverExponent_gt_one
    exact Real.rpow_pos_of_pos (by positivity) _
  let p := 1-Silver.nu
  have hp : 0 < p := sub_pos.mpr Silver.nu_lt_one
  let b := (c/(16*S))^(1/p)
  have hb : 0 < b := Real.rpow_pos_of_pos (div_pos hc (by positivity)) _
  let κ := min (1/2 : ℝ) b
  have hκ : 0 < κ := lt_min (by norm_num) hb
  have hκ1 : κ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hκb : κ ≤ b := min_le_right _ _
  have hbp : b^p=c/(16*S) := by
    dsimp only [b]
    rw [← Real.rpow_mul (by positivity : 0 ≤ c/(16*S)),show (1/p)*p=1 by field_simp,Real.rpow_one]
  have hpower := Real.rpow_le_rpow hκ.le hκb hp.le
  rw [hbp] at hpower
  have hmargin : S*κ^p ≤ c/16 := by
    have hh := mul_le_mul_of_nonneg_left hpower hS.le
    have hid : S*(c/(16*S))=c/16 := by field_simp <;> ring
    rwa [hid] at hh
  let c0 := min (Silver.nu/4) (c/(16*Silver.coefficient*C))
  have hc0 : 0 < c0 := lt_min (by have hh := Silver.nu_positive; positivity)
    (div_pos hc (by have hh := Silver.coefficient_positive; positivity))
  have hc0margin : Silver.coefficient*C*c0 ≤ c/16 := by
    have hh : c0 ≤ c/(16*Silver.coefficient*C) := min_le_right _ _
    have hmul := (le_div_iff₀ (by have hh := Silver.coefficient_positive; positivity : 0 < 16*Silver.coefficient*C)).mp hh
    nlinarith
  exact ⟨κ,hκ,hκ1,c0,hc0,min_le_left _ _,hmargin,hc0margin⟩

theorem terminal_power_eq_length (D : CounterexampleRanks) (k : ℕ) :
    (counterPadding D.sequence k)^Silver.nu=((D.sequence.schedules k).length : ℝ) := by
  unfold counterPadding
  rw [← Real.rpow_mul (Nat.cast_nonneg _),show Problem.silverExponent*Silver.nu=1 by nlinarith [nu_mul_exponent],Real.rpow_one]

theorem terminal_power_div_W_zero (D : CounterexampleRanks) :
    Tendsto (fun k => (counterPadding D.sequence k)^Silver.nu/rankW D k) atTop (𝓝 0) := by
  have hh := tendsto_inv_atTop_zero.comp (rankW_div_length_tendsto D)
  simpa only [Function.comp_def,inv_div,terminal_power_eq_length] using hh

theorem exponential_pad_error_zero (D : CounterexampleRanks) (c0 : ℝ) (hc0 : c0 ≤ Silver.nu/4) :
    Tendsto (fun k => Real.exp ((c0-Silver.nu/2)*rankX D k)) atTop (𝓝 0) := by
  have hr : 0 < Silver.nu/2-c0 := by linarith [Silver.nu_positive]
  have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp ((rankX_tendsto D).const_mul_atTop hr)
  apply hh.congr'
  apply Eventually.of_forall
  intro k
  exact congrArg Real.exp (show -((Silver.nu/2-c0)*rankX D k)=(c0-Silver.nu/2)*rankX D k by ring)

end
end SilverAudit.Bands
