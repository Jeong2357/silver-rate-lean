-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.FloorRankRefinement

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 2600000

theorem positive_part_idempotent (n : ℕ) (h : Fin n → ℝ) :
    (fun i => max (max (h i) 0) 0)=(fun i => max (h i) 0) := by
  funext i
  simp only [max_assoc,max_self]

theorem logRankWindow_positive_part (n : ℕ) (h : Fin n → ℝ) (L H : ℝ) :
    logRankWindow n (fun i => max (h i) 0) L H=logRankWindow n h L H := by
  unfold logRankWindow
  rw [rankedValue_positive_part]

theorem ThresholdPrefix.of_positive_part {n K : ℕ} {h : Fin n → ℝ} {θ : ℝ}
    (hh : ThresholdPrefix n (fun i => max (h i) 0) θ K) : ThresholdPrefix n h θ K := by
  refine ⟨hh.length_le,?_,?_⟩
  · simpa only [rankedValue_positive_part] using hh.selected_ge
  · simpa only [rankedValue_positive_part] using hh.remaining_le

/-- Both original pointwise conventions already contain the entire pointwise
data for the positive-mass schedule; no new GD bound is assumed. -/
theorem ThresholdEstimates.positive_part {n K : ℕ} {h : Fin n → ℝ} {θ B Λ W u C : ℝ}
    (hh : ThresholdEstimates n h K θ B Λ W u C) :
    ThresholdEstimates n (fun i => max (h i) 0) K θ B Λ W u C := by
  unfold ThresholdEstimates
  simp only [rankedValue_positive_part,positive_part_idempotent]
  exact ⟨hh.1,hh.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2,hh.2.2.2.2.1,hh.2.2.2.2.2⟩

theorem FullBandEstimates.positive_part {n : ℕ} {h : Fin n → ℝ} {L H B Λ W u C : ℝ}
    (hh : FullBandEstimates n h L H B Λ W u C) :
    FullBandEstimates n (fun i => max (h i) 0) L H B Λ W u C := by
  unfold FullBandEstimates
  simp only [logRankWindow_positive_part,rankPaddedWeight_positive_part,positive_part_idempotent]
  exact ⟨hh.1,hh.2.2,hh.2.2⟩

theorem WindowEstimates.positive_part {n a m : ℕ} {h : Fin n → ℝ} {B Λ W u C : ℝ}
    (hh : WindowEstimates n h a m B Λ W u C) :
    WindowEstimates n (fun i => max (h i) 0) a m B Λ W u C := by
  have hgain := hh.2.2.2.2
  simp only [rankPaddedWeight_positive_part] at hgain
  unfold WindowEstimates
  simp only [rankPaddedWeight_positive_part,positive_part_idempotent]
  exact ⟨hh.1,hh.2.2.2.1,hgain,hh.2.2.2.1,hgain⟩

end
end SilverAudit.Bands
