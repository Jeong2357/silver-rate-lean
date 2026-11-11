-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CutLogView

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 1800000

/-- The pointwise logarithmic upper bound for the actual signed threshold
cut, with an explicit constant and chronological partial ties allowed. -/
theorem threshold_rank_log_upper (n a K : ℕ) (h : Fin n → ℝ) (θ B Λ W : ℝ)
    (hθ : 2 < θ) (hB : 0 < B) (hBθ : B ≤ θ/2) (hΛ : θ ≤ Λ) (hW : 0 < W)
    (hT : ThresholdPrefix n h θ K) (haK : a<K)
    (henv : ∀ i : Fin n, a ≤ i.val → ((i.val : ℝ)+1)*(rankedValue n h i)^Silver.nu ≤ W) :
    rankPaddedLog n h K B Λ-Real.log Λ ≤
      (2*(2+Problem.silverExponent/(Problem.silverExponent-1))+2)*W*θ^(-Silver.nu) := by
  have hθ0 : 0 < θ := by linarith
  have hcount := threshold_rank_count n a K h θ W hθ0.le hT haK henv
  have htail := threshold_rank_tail n a K h θ W hθ0 hT haK henv
  have hraw := threshold_cut_log_raw n K h θ B Λ hθ hB hBθ hΛ hT
  let C := 2+Problem.silverExponent/(Problem.silverExponent-1)
  let M := ∑ j ∈ Finset.Ico K n,rankAt n (rankedValue n h) j
  let V := W*θ^(-Silver.nu)
  have hθpow := Real.rpow_pos_of_pos hθ0 Silver.nu
  have hcountV : (K : ℝ) ≤ V := by
    dsimp only [V]
    rw [Real.rpow_neg hθ0.le,← div_eq_mul_inv]
    exact (le_div_iff₀ hθpow).mpr (by nlinarith)
  have hK1 : 1 ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
  have htaildiv : M/θ ≤ C*V := by
    have hh := div_le_div_of_nonneg_right htail hθ0.le
    have hid : (C*W*θ^(1-Silver.nu))/θ=C*W*θ^(-Silver.nu) := by
      rw [Real.rpow_sub hθ0,Real.rpow_one,Real.rpow_neg hθ0.le]
      field_simp <;> ring
    change M/θ ≤ (C*W*θ^(1-Silver.nu))/θ at hh
    rw [hid] at hh
    simpa only [V,mul_assoc] using hh
  have hpad : (2*(K : ℝ)+1)*B/θ ≤ 2*V := by
    apply (div_le_iff₀ hθ0).mpr
    have hh := mul_le_mul_of_nonneg_left hBθ (by positivity : 0 ≤ 2*(K : ℝ)+1)
    have hmul := mul_le_mul_of_nonneg_right hcountV hθ0.le
    nlinarith
  have hid : (2*M+(2*(K : ℝ)+1)*B)/θ=2*(M/θ)+(2*(K : ℝ)+1)*B/θ := by ring
  change rankPaddedLog n h K B Λ-Real.log Λ ≤ (2*M+(2*(K : ℝ)+1)*B)/θ at hraw
  rw [hid] at hraw
  dsimp only [C,V] at htaildiv hpad
  nlinarith

end
end SilverAudit.Bands
