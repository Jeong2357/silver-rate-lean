-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.OptimalRate

/-! Public endpoint for the v1.0.0 release candidate.
The constant is chosen once before quantifying over horizons and real schedules.
All objective-class and normalization choices are in SilverAudit.Problem. -/
namespace SilverAudit.Release
noncomputable section

abbrev p : ℝ := Problem.silverExponent

/-- Worst-case normalized final error for an n-entry predetermined real schedule. -/
def R (n : ℕ) (h : Fin n → ℝ) : ENNReal :=
  Problem.worstCase (List.ofFn h)

/-- A single positive constant works for all positive horizons and all real
predetermined schedules, including negative and zero entries. -/
theorem silver_rate_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ h : Fin n → ℝ,
      ENNReal.ofReal (c * (n : ℝ)^(-p)) ≤ R n h := by
  obtain ⟨c,hc,hbound⟩ := Problem.sharp_lower_bound
  let c' := c * (2 : ℝ)^(-p)
  have hc' : 0 < c' := mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨c',hc',fun n hn h => ?_⟩
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hscale : (n : ℝ)+1 ≤ 2*(n : ℝ) := by linarith only [hn1]
  have hpower := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (n : ℝ)+1)
    hscale (neg_nonpos.mpr Bands.silverExponent_positive.le)
  have hscaled := mul_le_mul_of_nonneg_left hpower hc.le
  have hid : c*(2*(n : ℝ))^(-p)=c'*(n : ℝ)^(-p) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hnR.le]
    dsimp only [c']
    ring
  rw [hid] at hscaled
  have hlast := hbound (List.ofFn h)
  simp only [List.length_ofFn] at hlast
  exact (ENNReal.ofReal_le_ofReal hscaled).trans hlast

end
end SilverAudit.Release
