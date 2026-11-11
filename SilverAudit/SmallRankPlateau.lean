-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ThresholdInitialPower

namespace SilverAudit.Bands
open Capacity SignedIntervals Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 3200000

theorem eventually_exp_rankX_small (D : CounterexampleRanks) (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ k in atTop,Real.exp (-a*rankX D k)<ε := by
  filter_upwards [(rankX_tendsto D).eventually_ge_atTop ((1-Real.log ε)/a)] with k hk
  have hh := (div_le_iff₀ ha).mp hk
  rw [← Real.exp_log hε]
  apply Real.exp_lt_exp.mpr
  nlinarith

/-- The actual rank plateau may be shortened to a uniform small exponential
rate; all its vertices then lie above the square-root pad. -/
theorem small_rank_plateau (D : CounterexampleRanks) :
    ∃ κ : ℝ,0 < κ ∧ κ ≤ 1/2 ∧ ∃ c : ℝ,0 < c ∧ c ≤ Silver.nu/8 ∧ ∀ᶠ k in atTop,
      (((D.rank k).val : ℝ)+1)*Real.exp (c*rankX D k) < ((D.sequence.schedules k).length : ℝ)+1 ∧
      ∀ i : Fin (D.sequence.schedules k).length,(D.rank k).val ≤ i.val →
        (i.val : ℝ)+1 ≤ (((D.rank k).val : ℝ)+1)*Real.exp (c*rankX D k) →
        κ*rankW D k ≤ ((i.val : ℝ)+1)*(rankedValue (D.sequence.schedules k).length
          (fun j => (D.sequence.schedules k)[j.val]) i)^Silver.nu ∧
        Real.exp (rankX D k/2) < rankedValue (D.sequence.schedules k).length
          (fun j => (D.sequence.schedules k)[j.val]) i := by
  obtain ⟨κ0,hκ0,c0,hc0,hplateau⟩ := counterexample_rank_plateau D
  let κ := min κ0 (1/2)
  let c := min c0 (Silver.nu/8)
  have hκ : 0 < κ := lt_min hκ0 (by norm_num)
  have hc : 0 < c := lt_min hc0 (div_pos Silver.nu_positive (by norm_num))
  have hκbound : κ ≤ 1/2 := min_le_right _ _
  have hcbound : c ≤ Silver.nu/8 := min_le_right _ _
  have hrate : 0 < Silver.nu/2-c := by linarith [Silver.nu_positive]
  refine ⟨κ,hκ,hκbound,c,hc,hcbound,?_⟩
  filter_upwards [hplateau,(rankX_tendsto D).eventually_ge_atTop 0,rankHeight_eventually_positive D,
    eventually_exp_rankX_small D (Silver.nu/2-c) κ hrate hκ] with k hp hX hh hsmall
  have hR : 0 ≤ ((D.rank k).val : ℝ)+1 := by positivity
  have hW : 0 < rankW D k := mul_pos (by positivity) (Real.rpow_pos_of_pos hh _)
  have hradius : (((D.rank k).val : ℝ)+1)*Real.exp (c*rankX D k) ≤
      (((D.rank k).val : ℝ)+1)*Real.exp (c0*rankX D k) := by
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left _ _) hX)) hR
  refine ⟨hradius.trans_lt hp.1,?_⟩
  intro i hir hiwindow
  have hlow := hp.2 i hir (hiwindow.trans hradius)
  have hκscale := mul_le_mul_of_nonneg_right (min_le_left κ0 (1/2)) hW.le
  have hweight : κ*rankW D k ≤ ((i.val : ℝ)+1)*(rankedValue (D.sequence.schedules k).length
      (fun j => (D.sequence.schedules k)[j.val]) i)^Silver.nu := hκscale.trans hlow
  have heq : rankW D k=(((D.rank k).val : ℝ)+1)*(Real.exp (rankX D k))^Silver.nu := by
    change rankW D k=(((D.rank k).val : ℝ)+1)*(Real.exp (Real.log (rankHeight D k)))^Silver.nu
    rw [Real.exp_log hh]
    rfl
  have hsmall' : Real.exp ((c-Silver.nu/2)*rankX D k)<κ := by
    convert hsmall using 1 <;> congr 1 <;> ring
  exact ⟨hweight,rank_above_exponential_pad (((D.rank k).val : ℝ)+1) (rankX D k) c ((i.val : ℝ)+1)
    (rankW D k) (rankedValue (D.sequence.schedules k).length (fun j => (D.sequence.schedules k)[j.val]) i) κ
    (by positivity) (rankedValue_nonnegative _ _ _) hiwindow hW heq hsmall' hweight⟩

end
end SilverAudit.Bands
