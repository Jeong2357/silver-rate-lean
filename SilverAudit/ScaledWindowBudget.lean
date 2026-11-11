-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ThresholdPrefixes

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 2200000

/-- All constants in the pointwise window budget are uniform in the number
of insertions, the band parameter, and W. -/
theorem scaled_actual_window_budget (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n a m : ℕ) (h : Fin n → ℝ) (B Λ W u : ℝ),
      ∀ ham : a+m<n, 2 ≤ B → 0 ≤ Λ → 0 ≤ W → 1 ≤ u →
      B < rankedValue n h ⟨a+m,ham⟩ →
      (∀ j : ℕ,1 ≤ j → j ≤ m+1 →
        -(C/u)*((a+j : ℕ)+1 : ℕ) ≤ rankPaddedLog n h (a+j) B Λ-Real.log Λ) →
      rankPaddedWeight n h a B*(rankPaddedLog n h a B Λ-Real.log Λ) ≤ C*W →
      ((a : ℝ)+2)*rankPaddedWeight n h a B+
        (∑ j ∈ Finset.range m,rankPaddedWeight n h (a+j+1) B) ≤ 2*W+C*W*u →
      rankPaddedPotential n h (a+m+1) B Λ ≤ C*W →
      (∑ j ∈ Finset.range (m+1),rankPaddedExcess n h (a+j) B Λ) ≤ K*W ∧
      |∑ j ∈ Finset.range (m+1),rankPaddedWeight n h (a+j) B*rankPaddedGain n h (a+j) B Λ| ≤ K*W := by
  have hCp : 0 < C := by linarith
  have hcf := Silver.coefficient_positive
  let G := C^2+3*C
  have hG : 0 < G := by dsimp [G]; positivity
  let K := Silver.coefficient*G+C+G+C/Silver.coefficient+1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,fun n a m h B Λ W u ham hB hΛ hW hu hlast hfloor hfirst hdrift hPend => ?_⟩
  have hup : 0 < u := by linarith
  have hD : 0 ≤ 2*W+C*W*u := by positivity
  have hb := actual_rank_window_gain_budget n a m h B Λ (C/u) (C*W) (2*W+C*W*u) (C*W)
    ham hB hΛ (div_nonneg hCp.le hup.le) (mul_nonneg hCp.le hW) hD (mul_nonneg hCp.le hW)
    hlast hfloor hfirst hdrift hPend
  have hsmall : C*W+(C/u)*(2*W+C*W*u) ≤ G*W := by
    have hnum : 0 ≤ 2*C*W := by positivity
    have hdiv : (2*C*W)/u ≤ 2*C*W := (div_le_iff₀ hup).mpr (by nlinarith [mul_nonneg hnum (sub_nonneg.mpr hu)])
    have hid : C*W+(C/u)*(2*W+C*W*u)=(C+C^2)*W+(2*C*W)/u := by field_simp <;> ring
    rw [hid]
    dsimp only [G]
    nlinarith
  have hE := hb.1.trans (add_le_add (mul_le_mul_of_nonneg_left hsmall hcf.le) le_rfl)
  have hGain := hb.2.trans (add_le_add hsmall le_rfl)
  have hfrac : 0 ≤ C/Silver.coefficient := div_nonneg hCp.le hcf.le
  have hmul : 0 ≤ Silver.coefficient*G := mul_nonneg hcf.le hG.le
  have hKE : Silver.coefficient*G+C ≤ K := by dsimp only [K]; linarith
  have hKG : G+C/Silver.coefficient ≤ K := by dsimp only [K]; linarith
  rw [show C*W/Silver.coefficient=(C/Silver.coefficient)*W by ring] at hGain
  have hKEW := mul_le_mul_of_nonneg_right hKE hW
  have hKGW := mul_le_mul_of_nonneg_right hKG hW
  constructor <;> dsimp only [K] at hKEW hKGW ⊢ <;> nlinarith

end
end SilverAudit.Bands
