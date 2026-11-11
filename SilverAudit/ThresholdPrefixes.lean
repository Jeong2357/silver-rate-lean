-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ActualWindowBudget

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 2000000

theorem thresholdPrefix_before_rank (n K : ℕ) (h : Fin n → ℝ) (hK : K<n) :
    ThresholdPrefix n h (rankedValue n h ⟨K,hK⟩) K := by
  refine ⟨hK.le,?_,?_⟩
  · intro i hi
    exact rankedValue_antitone n h (show i ≤ ⟨K,hK⟩ from hi.le)
  · intro i hi
    exact rankedValue_antitone n h (show (⟨K,hK⟩ : Fin n) ≤ i from hi)

theorem thresholdPrefix_after_rank (n K : ℕ) (h : Fin n → ℝ) (hK0 : 0 < K) (hK : K ≤ n) :
    ThresholdPrefix n h (rankedValue n h ⟨K-1,by omega⟩) K := by
  refine ⟨hK,?_,?_⟩
  · intro i hi
    exact rankedValue_antitone n h (show i ≤ ⟨K-1,by omega⟩ from by change i.val ≤ K-1; omega)
  · intro i hi
    exact rankedValue_antitone n h (show (⟨K-1,by omega⟩ : Fin n) ≤ i from by change K-1 ≤ i.val; omega)

/-- The starting logarithmic cost multiplied by its actual insertion weight
is O(W), as required by the finite Abel window budget. -/
theorem starting_weighted_log_bound (n r a : ℕ) (h : Fin n → ℝ) (B Λ W : ℝ)
    (ha : a<n) (hra : r<a) (hB : 0 ≤ B) (hBp : 0 < B)
    (hθ : 2 < rankedValue n h ⟨a,ha⟩) (hBθ : B ≤ rankedValue n h ⟨a,ha⟩/2)
    (hΛ : rankedValue n h ⟨a,ha⟩ ≤ Λ) (hW : 0 < W)
    (henv : ∀ i : Fin n,r ≤ i.val → ((i.val : ℝ)+1)*(rankedValue n h i)^Silver.nu ≤ W) :
    rankPaddedWeight n h a B*(rankPaddedLog n h a B Λ-Real.log Λ) ≤
      (2*(2+Problem.silverExponent/(Problem.silverExponent-1))+2)*W := by
  let θ := rankedValue n h ⟨a,ha⟩
  let C := 2*(2+Problem.silverExponent/(Problem.silverExponent-1))+2
  have hC : 0 < C := by have := silverExponent_gt_one; dsimp [C]; positivity
  have hθ0 : 0 < θ := by dsimp [θ]; linarith
  have hlog := threshold_rank_log_upper n r a h θ B Λ W hθ hBp hBθ hΛ hW (thresholdPrefix_before_rank n a h ha) hra henv
  have hstep : 0 ≤ θ-B := by linarith
  have hpow := Real.rpow_le_rpow hstep (show θ-B ≤ θ by linarith) Silver.nu_positive.le
  have hwp : 0 ≤ rankPaddedWeight n h a B := by
    unfold rankPaddedWeight
    rw [rankAt,dif_pos ha]
    exact Real.rpow_nonneg hstep _
  have hm := mul_le_mul_of_nonneg_left hlog hwp
  have hweight : rankPaddedWeight n h a B ≤ θ^Silver.nu := by
    unfold rankPaddedWeight
    rw [rankAt,dif_pos ha]
    exact hpow
  have htail0 : 0 ≤ C*W*θ^(-Silver.nu) := mul_nonneg (mul_nonneg hC.le hW.le) (Real.rpow_nonneg hθ0.le _)
  have hm' := mul_le_mul_of_nonneg_right hweight htail0
  have hid : θ^Silver.nu*(C*W*θ^(-Silver.nu))=C*W := by
    rw [Real.rpow_neg hθ0.le]
    have hp := (Real.rpow_pos_of_pos hθ0 Silver.nu).ne'
    field_simp <;> ring
  rw [hid] at hm'
  dsimp only [C] at hm'
  nlinarith

end
end SilverAudit.Bands
