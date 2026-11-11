-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CartesianBandRanks

namespace SilverAudit.Bands
open Set
noncomputable section
set_option maxHeartbeats 2800000

/-- Consecutive-window budgets include the entire actual band, with both
mass conventions and the empty-band case handled explicitly. -/
theorem windowEstimates_full_gain (n : ℕ) (h : Fin n → ℝ) (L H B Λ W u C : ℝ)
    (hCW : 0 ≤ C*W)
    (hwindow : ∀ a m : ℕ,a+m<n →
      (∀ i : Fin n,a ≤ i.val → i.val ≤ a+m →
        0 < rankedValue n h i ∧ Real.log (rankedValue n h i) ∈ Icc L H) →
      WindowEstimates n h a m B Λ W u C) :
    |∑ i ∈ logRankWindow n h L H,rankPaddedWeight n h i.val B*rankPaddedGain n h i.val B Λ| ≤ C*W ∧
    |∑ i ∈ logRankWindow n h L H,rankPaddedWeight n (fun j => max (h j) 0) i.val B*
      rankPaddedGain n (fun j => max (h j) 0) i.val B Λ| ≤ C*W := by
  classical
  by_cases hS : (logRankWindow n h L H).Nonempty
  · obtain ⟨a,m,ham,hinterval,hband⟩ := logRankWindow_interval n h L H hS
    have hh := hwindow a m ham hband
    rw [hinterval,
      sum_rank_interval n a m ham (fun j => rankPaddedWeight n h j B*rankPaddedGain n h j B Λ),
      sum_rank_interval n a m ham (fun j => rankPaddedWeight n (fun i => max (h i) 0) j B*
        rankPaddedGain n (fun i => max (h i) 0) j B Λ)]
    exact ⟨hh.2.2.1,hh.2.2.2.2⟩
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hS
    simpa only [hempty,Finset.sum_empty,abs_zero,and_self] using hCW

end
end SilverAudit.Bands
