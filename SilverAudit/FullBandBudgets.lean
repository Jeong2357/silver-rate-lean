-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.BandWindowBudgets

namespace SilverAudit.Bands
open Capacity SignedIntervals Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 2400000

def FullBandEstimates (n : ℕ) (h : Fin n → ℝ) (L H B Λ W u C : ℝ) : Prop :=
  (∑ i ∈ logRankWindow n h L H,rankPaddedWeight n h i.val B) ≤ C*W*u ∧
  (∑ i ∈ logRankWindow n h L H,rankPaddedExcess n h i.val B Λ) ≤ C*W ∧
  (∑ i ∈ logRankWindow n h L H,rankPaddedExcess n (fun j => max (h j) 0) i.val B Λ) ≤ C*W

theorem windowEstimates_full_band (n : ℕ) (h : Fin n → ℝ) (L H B Λ W u C : ℝ)
    (hCW : 0 ≤ C*W) (hu : 0 ≤ u)
    (hwindow : ∀ a m : ℕ,a+m<n →
      (∀ i : Fin n,a ≤ i.val → i.val ≤ a+m →
        0 < rankedValue n h i ∧ Real.log (rankedValue n h i) ∈ Icc L H) →
      WindowEstimates n h a m B Λ W u C) :
    FullBandEstimates n h L H B Λ W u C := by
  classical
  by_cases hS : (logRankWindow n h L H).Nonempty
  · obtain ⟨a,m,ham,hinterval,hband⟩ := logRankWindow_interval n h L H hS
    have hh := hwindow a m ham hband
    unfold FullBandEstimates
    rw [hinterval]
    rw [sum_rank_interval n a m ham (fun j => rankPaddedWeight n h j B),
      sum_rank_interval n a m ham (fun j => rankPaddedExcess n h j B Λ),
      sum_rank_interval n a m ham (fun j => rankPaddedExcess n (fun i => max (h i) 0) j B Λ)]
    exact ⟨hh.1,hh.2.1,hh.2.2.2.1⟩
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hS
    unfold FullBandEstimates
    simp only [hempty,Finset.sum_empty]
    exact ⟨mul_nonneg hCW hu,hCW,hCW⟩

/-- Uniform budgets for the entire vertex set of a raw logarithmic band. -/
theorem full_band_budgets (D : CounterexampleRanks) (α β c1 η : ℝ)
    (hc1 : 0 < c1) (hc1α : c1 < α) (hαβ : α ≤ β) (hη : 0 < η) (hη1 : η < 1) :
    ∃ C : ℝ,0 < C ∧ ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ᶠ k in atTop,
      ∀ u : ℝ,u0 ≤ u → β*u ≤ (1-η)*rankX D k →
      FullBandEstimates (D.sequence.schedules k).length (fun j => (D.sequence.schedules k)[j.val])
        (α*u) (β*u) (Real.exp (c1*u)) (counterPadding D.sequence k) (rankW D k) u C := by
  obtain ⟨C,hC,u0,hu0,hwindow⟩ := band_window_budgets D α β c1 η hc1 hc1α hαβ hη hη1
  refine ⟨C,hC,u0,hu0,?_⟩
  filter_upwards [hwindow,rankHeight_eventually_positive D] with k hk hh
  intro u hu hmargin
  have hW : 0 < rankW D k := mul_pos (by positivity) (Real.rpow_pos_of_pos hh _)
  exact windowEstimates_full_band _ _ _ _ _ _ _ _ _ (mul_nonneg hC.le hW.le)
    (by linarith [hu0.trans hu]) (hk u hu hmargin)

end
end SilverAudit.Bands
