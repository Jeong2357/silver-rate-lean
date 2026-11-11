-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RankPrefixProper
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace SilverAudit.Bands
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1600000

/-- The integral test gives a uniform tail bound, including K=0 and empty tails. -/
theorem rank_tail_series (p : ℝ) (hp : 1 < p) (K n : ℕ) :
    ∑ j ∈ Finset.Ico K n, ((j : ℝ)+1)^(-p) ≤ p/(p-1)*((K : ℝ)+1)^(1-p) := by
  have hden : 0 < p-1 := by linarith
  have hK0 : 0 < (K : ℝ)+1 := by positivity
  have hpow : 0 ≤ ((K : ℝ)+1)^(1-p) := Real.rpow_nonneg hK0.le _
  by_cases hKn : K < n
  · have hanti : AntitoneOn (fun x : ℝ => x^(-p)) (Icc (↑(K+1) : ℝ) n) := by
      intro x hx y hy hxy
      exact Real.rpow_le_rpow_of_nonpos (by have := hx.1; push_cast at this; linarith) hxy (by linarith)
    have hint := integrableOn_Ioi_rpow_of_lt (by linarith : -p < -1)
      (by positivity : (0 : ℝ) < (K+1 : ℕ))
    have htail := hanti.sum_Ico_le_integral hint (fun t ht => Real.rpow_nonneg ((show (0 : ℝ) < (K+1 : ℕ) by positivity).trans ht).le _)
    rw [integral_Ioi_rpow_of_lt (by linarith : -p < -1) (by positivity : (0 : ℝ) < (K+1 : ℕ))] at htail
    have hsplit := Finset.sum_erase_add (Finset.Ico K n) (fun j : ℕ => ((j : ℝ)+1)^(-p))
      (Finset.mem_Ico.mpr ⟨le_rfl,hKn⟩)
    rw [← Nat.Ico_succ_left_eq_erase_Ico] at hsplit
    have hfirst : ((K : ℝ)+1)^(-p) ≤ ((K : ℝ)+1)^(1-p) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) K]) (by linarith)
    have hval : -(↑(K+1) : ℝ)^(-p+1)/(-p+1)=((K : ℝ)+1)^(1-p)/(p-1) := by
      push_cast
      rw [show -p+1=1-p by ring]
      have hneg : 1-p ≠ 0 := by linarith
      field_simp <;> ring
    rw [hval] at htail
    push_cast at htail
    have hid : ((K : ℝ)+1)^(1-p)+((K : ℝ)+1)^(1-p)/(p-1)=p/(p-1)*((K : ℝ)+1)^(1-p) := by
      field_simp <;> ring
    linarith
  · rw [Finset.Ico_eq_empty_of_le (le_of_not_gt hKn),Finset.sum_empty]
    exact mul_nonneg (div_nonneg (by linarith) hden.le) hpow

end
end SilverAudit.Bands
