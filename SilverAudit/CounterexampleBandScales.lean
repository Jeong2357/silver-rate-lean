-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.DyadicBoundaryChoice

namespace SilverAudit.Bands
open Capacity SignedIntervals Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 3000000

def bandBottomScale (D : CounterexampleRanks) (k : ℕ) : ℝ :=
  Real.log (rankW D k/((D.sequence.schedules k).length : ℝ))/(4*Silver.nu)

def bandTopScale (D : CounterexampleRanks) (z : ℝ) (k : ℕ) : ℝ := (1-z/2)*rankX D k

theorem bandBottomScale_tendsto (D : CounterexampleRanks) : Tendsto (bandBottomScale D) atTop atTop := by
  have hh := Real.tendsto_log_atTop.comp (rankW_div_length_tendsto D)
  change Tendsto (fun k => Real.log (rankW D k/((D.sequence.schedules k).length : ℝ))/(4*Silver.nu)) atTop atTop
  simpa only [Function.comp_def] using hh.atTop_div_const
    (mul_pos (by norm_num) Silver.nu_positive)

theorem bandTopScale_tendsto (D : CounterexampleRanks) (z : ℝ) (hz : z ≤ 1/4) :
    Tendsto (bandTopScale D z) atTop atTop := by
  have hh := (rankX_tendsto D).const_mul_atTop (by linarith : 0 < 1-z/2)
  exact hh

/-- The logarithmic bottom scale is at most a quarter of X, from the actual
rank peak identity and its actual finite index bound. -/
theorem bandBottomScale_le_X (D : CounterexampleRanks) :
    ∀ᶠ k in atTop,bandBottomScale D k ≤ rankX D k/4 := by
  filter_upwards [rankHeight_eventually_positive D] with k hh
  let n := (D.sequence.schedules k).length
  have hn : 0 < n := Nat.zero_lt_of_lt (D.rank k).isLt
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr : ((D.rank k).val : ℝ)+1 ≤ (n : ℝ) := by exact_mod_cast (D.rank k).isLt
  have hW : 0 < rankW D k := mul_pos (by positivity) (Real.rpow_pos_of_pos hh _)
  have hquot : rankW D k/(n : ℝ) ≤ (rankHeight D k)^Silver.nu := by
    apply (div_le_iff₀ hnr).mpr
    have hm := mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hh.le Silver.nu)
    simpa only [rankW,rankHeight,mul_comm] using hm
  have hlog := Real.log_le_log (div_pos hW hnr) hquot
  rw [Real.log_rpow hh] at hlog
  change Real.log (rankW D k/(n : ℝ))/(4*Silver.nu) ≤ rankX D k/4
  apply (div_le_iff₀ (mul_pos (by norm_num) Silver.nu_positive)).mpr
  change Real.log (rankW D k/(n : ℝ)) ≤ _
  have hx : Real.log (rankHeight D k)=rankX D k := rfl
  rw [hx] at hlog
  nlinarith

/-- Concrete scales used by the multiband construction; the entire dyadic
family fits the proved proportional upper margin of X. -/
theorem counterexample_band_scales (D : CounterexampleRanks) (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1/4) :
    Tendsto (bandBottomScale D) atTop atTop ∧ Tendsto (bandTopScale D z) atTop atTop ∧
      ∀ᶠ k in atTop,0 < bandBottomScale D k ∧ 2*bandBottomScale D k ≤ bandTopScale D z k ∧
        (1+3*(z/128))*bandTopScale D z k ≤ (1-z/4)*rankX D k := by
  refine ⟨bandBottomScale_tendsto D,bandTopScale_tendsto D z hz1,?_⟩
  filter_upwards [bandBottomScale_le_X D,(bandBottomScale_tendsto D).eventually_gt_atTop 0,
    (rankX_tendsto D).eventually_ge_atTop 0] with k hy hyp hX
  have hcoef : (1+3*(z/128))*(1-z/2) ≤ 1-z/4 := by nlinarith
  have hscale := mul_le_mul_of_nonneg_right hcoef hX
  refine ⟨hyp,?_,?_⟩
  · dsimp [bandTopScale]
    nlinarith
  · simpa only [bandTopScale,mul_assoc] using hscale

end
end SilverAudit.Bands
