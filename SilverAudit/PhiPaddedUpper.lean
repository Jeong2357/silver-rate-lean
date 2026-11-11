-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ArcCostAsymptotic
import SilverAudit.PhiRegularity

namespace SilverAudit.ArcCost
noncomputable section
set_option maxHeartbeats 1600000

/-- Uniform padding comparison for every mass, including tiny masses.
The pad is exp(X/2) and the multiplicative overhead is O(1/X). -/
theorem phi_padded_upper : ∃ C > 0, ∃ X0 > 0, ∀ X : ℝ, X0 ≤ X → ∀ s : ℝ, 0 ≤ s →
    phi s ≤ (1+C/X)*(s+Real.exp (X/2)) := by
  obtain ⟨c,hc,s0,hs0,hupper⟩ := phi_asymptotic_upper
  have hφ := phi_positive 0 (by norm_num)
  let M := max s0 (phi 0+3)
  have hM0 : 0 < M := hs0.trans_le (le_max_left _ _)
  have hMφ : phi 0+3 ≤ M := le_max_right _ _
  have hMs : s0 ≤ M := le_max_left _ _
  have hM1 : 1 ≤ M := by linarith
  let X0 := 4*Real.log M+4
  have hX0 : 0 < X0 := by have hh := Real.log_nonneg hM1; dsimp [X0]; linarith
  refine ⟨4*c,by linarith,X0,hX0,fun X hX s hs => ?_⟩
  have hXp : 0 < X := hX0.trans_le hX
  have hlogM : Real.log M ≤ X/4 := by dsimp [X0] at hX; linarith
  have hMu : M ≤ Real.exp (X/4) := by
    have hh := Real.exp_le_exp.mpr hlogM
    rw [Real.exp_log hM0] at hh
    exact hh
  have hfac : 0 < 1+4*c/X := by positivity
  have hsquare : (Real.exp (X/4))^2=Real.exp (X/2) := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  by_cases hsmall : s ≤ Real.exp (X/4)
  · have hsimple := phi_upper_increment 0 s le_rfl hs
    rw [zero_add] at hsimple
    have hu3 : 3 ≤ Real.exp (X/4) := by linarith
    have hmul := mul_nonneg (Real.exp_nonneg (X/4)) (show 0 ≤ Real.exp (X/4)-3 by linarith)
    have hpad : phi s ≤ Real.exp (X/2) := by rw [← hsquare]; nlinarith
    have hinc : 0 ≤ (4*c/X)*(s+Real.exp (X/2)) := by positivity
    nlinarith
  · have hsu : Real.exp (X/4) ≤ s := le_of_not_ge hsmall
    have hsp : 0 < s := (Real.exp_pos _).trans_le hsu
    have hlog := Real.log_le_log (Real.exp_pos (X/4)) hsu
    rw [Real.log_exp] at hlog
    have hlogp : 0 < Real.log s := by linarith
    have hphi := hupper s (hMs.trans (hMu.trans hsu))
    have hratio : c/Real.log s ≤ 4*c/X :=
      (div_le_div_iff₀ hlogp hXp).mpr (by nlinarith)
    have hmult := mul_le_mul_of_nonneg_left hratio hs
    have hextra := mul_nonneg hfac.le (Real.exp_nonneg (X/2))
    nlinarith

end
end SilverAudit.ArcCost
