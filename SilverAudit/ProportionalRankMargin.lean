-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.PointwiseWindowFinite

namespace SilverAudit.Bands
open Capacity SignedIntervals Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 2200000

/-- Every fixed proportional upper margin of X is exponentially below the
terminal padding, as follows from the proved largest-step growth estimate. -/
theorem proportional_rank_margin_zero (D : CounterexampleRanks) (η : ℝ) (hη : 0 < η) (hη1 : η < 1) :
    Tendsto (fun k => Real.exp ((1-η)*rankX D k)/counterPadding D.sequence k) atTop (𝓝 0) := by
  let p := Problem.silverExponent
  let ε := η*p/(4*(1-η))
  have hp : 0 < p := silverExponent_positive
  have hpower : 0 < 1-η := sub_pos.mpr hη1
  have hε : 0 < ε := div_pos (mul_pos hη hp) (mul_pos (by norm_num) hpower)
  obtain ⟨C,hC,hgrowth⟩ := counterexample_step_growth D.sequence ε hε
  let δ := η*p/2
  have hδ : 0 < δ := div_pos (mul_pos hη hp) (by norm_num)
  have hδeq : (p+2*ε)*(1-η)-p= -δ := by
    dsimp only [ε,δ]
    field_simp <;> ring
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).comp D.sequence.lengths_escape
  have hzero := (tendsto_rpow_neg_atTop hδ).comp hn
  have hupperZero : Tendsto (fun k => C^(1-η)*((D.sequence.schedules k).length : ℝ)^(-δ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using hzero.const_mul (C^(1-η))
  apply squeeze_zero' (Eventually.of_forall (fun k => div_nonneg (Real.exp_nonneg _) (by have := D.padding_large k; linarith))) _ hupperZero
  filter_upwards [hgrowth,rankHeight_eventually_positive D,D.sequence.lengths_escape.eventually_ge_atTop 1] with k hg hh hn1
  let n := (D.sequence.schedules k).length
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hbound : rankHeight D k ≤ C*(n : ℝ)^(p+2*ε) := by
    have hi := hg (rankOrder n (fun j => (D.sequence.schedules k)[j.val]) (D.rank k))
    exact hi
  have hpwr := Real.rpow_le_rpow hh.le hbound hpower.le
  rw [Real.mul_rpow hC.le (Real.rpow_nonneg hn0.le _),← Real.rpow_mul hn0.le] at hpwr
  have hPad : counterPadding D.sequence k=(n : ℝ)^p := rfl
  have hquot := div_le_div_of_nonneg_right hpwr (Real.rpow_nonneg hn0.le p)
  have hident : C^(1-η)*(n : ℝ)^((p+2*ε)*(1-η))/(n : ℝ)^p=C^(1-η)*(n : ℝ)^(-δ) := by
    rw [mul_div_assoc,← Real.rpow_sub hn0,hδeq]
  rw [hident] at hquot
  have hexp : Real.exp ((1-η)*rankX D k)=(rankHeight D k)^(1-η) := by
    change Real.exp ((1-η)*Real.log (rankHeight D k))=(rankHeight D k)^(1-η)
    rw [Real.rpow_def_of_pos hh]
    congr 1
    ring
  rw [hexp,hPad]
  exact hquot

/-- All actual log thresholds below that proportional margin are eventually
below lambda, uniformly over the threshold. -/
theorem proportional_rank_margin_below_padding (D : CounterexampleRanks) (η : ℝ) (hη : 0 < η) (hη1 : η < 1) :
    ∀ᶠ k in atTop, ∀ x : ℝ,x ≤ (1-η)*rankX D k → Real.exp x ≤ counterPadding D.sequence k := by
  filter_upwards [(proportional_rank_margin_zero D η hη hη1).eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with k hk
  intro x hx
  have hp : 0 < counterPadding D.sequence k := by linarith [D.padding_large k]
  have hmargin := (div_lt_one hp).mp hk
  exact (Real.exp_le_exp.mpr hx).trans hmargin.le

end
end SilverAudit.Bands
