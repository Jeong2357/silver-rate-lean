-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.PositiveRankStates

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 2200000

/-- Both signed and positive-mass pointwise bounds for every actual ranked
threshold cut, including any initial chronological segment of equal steps. -/
theorem threshold_pointwise_bounds : ∃ C : ℝ, 0 < C ∧ ∀ (n a K : ℕ) (h : Fin n → ℝ) (θ B Λ W δ : ℝ),
    2 < θ → 2 ≤ B → B ≤ θ/2 → θ ≤ Λ → 0 < W → Λ^Silver.nu ≤ W →
    ThresholdPrefix n h θ K → a<K →
    (∀ i : Fin n, a ≤ i.val → ((i.val : ℝ)+1)*(rankedValue n h i)^Silver.nu ≤ W) →
    0 ≤ δ → (∀ s : ℝ, 0 ≤ s → ArcCost.phi s ≤ (1+δ)*(s+B)) →
    Problem.worstCase (List.ofFn h) ≤ ENNReal.ofReal (1/(2*Λ)) →
    (K : ℝ)*θ^Silver.nu ≤ W ∧
    (∑ j ∈ Finset.Ico K n,rankAt n (rankedValue n h) j) ≤ C*W*θ^(1-Silver.nu) ∧
    rankPaddedPotential n h K B Λ ≤ C*W ∧
    (-δ*((K : ℝ)+1) ≤ rankPaddedLog n h K B Λ-Real.log Λ ∧
      rankPaddedLog n h K B Λ-Real.log Λ ≤ C*W*θ^(-Silver.nu)) ∧
    rankPaddedPotential n (fun i => max (h i) 0) K B Λ ≤ C*W ∧
    (-δ*((K : ℝ)+1) ≤ rankPaddedLog n (fun i => max (h i) 0) K B Λ-Real.log Λ ∧
      rankPaddedLog n (fun i => max (h i) 0) K B Λ-Real.log Λ ≤ C*W*θ^(-Silver.nu)) := by
  let T := 2+Problem.silverExponent/(Problem.silverExponent-1)
  have hT : 0 < T := by have := silverExponent_gt_one; dsimp [T]; positivity
  let P := T^Silver.nu*(2 : ℝ)^(1-Silver.nu)+3
  have hP : 0 < P := by dsimp [P]; positivity
  let L := 2*T+2
  have hL : 0 < L := by dsimp [L]; positivity
  let C := T+P+L+1
  have hC : 0 < C := by dsimp [C]; linarith
  have hTC : T ≤ C := by dsimp [C]; linarith
  have hPC : P ≤ C := by dsimp [C]; linarith
  have hLC : L ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC,fun n a K h θ B Λ W δ hθ hB hBθ hΛ hW hterminal hThreshold haK henv hδ hphi herror => ?_⟩
  have hθ0 : 0 < θ := by linarith
  have hB0 : 0 < B := by linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  have hbig : ∀ i : Fin n, i.val<K → B < rankedValue n h i := fun i hi => lt_of_lt_of_le (by linarith) (hThreshold.selected_ge i hi)
  have hcount := threshold_rank_count n a K h θ W hθ0.le hThreshold haK henv
  have htail := threshold_rank_tail n a K h θ W hθ0 hThreshold haK henv
  have hpotential := threshold_rank_potential n a K h θ B Λ W hθ hB0.le (by linarith) hΛ0 hW hterminal hThreshold haK henv
  have hlog := threshold_rank_log_upper n a K h θ B Λ W hθ hB0 hBθ hΛ hW hThreshold haK henv
  have hfloor := rank_padded_log_floor n K h B Λ δ hThreshold.length_le hB (by linarith) hδ hbig hphi herror
  have hThresholdPos : ThresholdPrefix n (fun i => max (h i) 0) θ K := by
    constructor
    · exact hThreshold.length_le
    · simpa only [rankedValue_positive_part] using hThreshold.selected_ge
    · simpa only [rankedValue_positive_part] using hThreshold.remaining_le
  have henvPos : ∀ i : Fin n, a ≤ i.val → ((i.val : ℝ)+1)*(rankedValue n (fun j => max (h j) 0) i)^Silver.nu ≤ W := by
    simpa only [rankedValue_positive_part] using henv
  have hpotentialPos := threshold_rank_potential n a K (fun i => max (h i) 0) θ B Λ W hθ hB0.le (by linarith) hΛ0 hW hterminal hThresholdPos haK henvPos
  have hlogPos := threshold_rank_log_upper n a K (fun i => max (h i) 0) θ B Λ W hθ hB0 hBθ hΛ hW hThresholdPos haK henvPos
  have hselected : ∀ i, rankMask n h K i=true → B < h i := by
    intro i hi
    have hri : ((rankOrder n h).symm i).val<K := by simpa [rankMask] using hi
    have hv := hbig ((rankOrder n h).symm i) hri
    simp only [rankedValue,Equiv.apply_symm_apply] at hv
    rcases lt_max_iff.mp hv with hh | hz
    · exact hh
    · linarith
  have hmono := cutLog_le_positive_part n h (rankMask n h K) B Λ hB hΛ0 hselected
  have hfloorPos : -δ*((K : ℝ)+1) ≤ rankPaddedLog n (fun i => max (h i) 0) K B Λ-Real.log Λ := by
    unfold rankPaddedLog at hfloor ⊢
    rw [rankMask_positive_part]
    linarith
  have htailC := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTC hW.le) (Real.rpow_nonneg hθ0.le (1-Silver.nu))
  have hpotentialC := mul_le_mul_of_nonneg_right hPC hW.le
  have hlogC := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLC hW.le) (Real.rpow_nonneg hθ0.le (-Silver.nu))
  exact ⟨hcount,htail.trans htailC,hpotential.trans hpotentialC,⟨hfloor,hlog.trans hlogC⟩,
    hpotentialPos.trans hpotentialC,⟨hfloorPos,hlogPos.trans hlogC⟩⟩

end
end SilverAudit.Bands
