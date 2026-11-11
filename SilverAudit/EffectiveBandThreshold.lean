-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RankIntegralBudget

namespace SilverAudit.Bands
open Set
noncomputable section
set_option maxHeartbeats 2400000

theorem strictRankCount_positive_part (n : ℕ) (h : Fin n → ℝ) (θ : ℝ) :
    strictRankCount n (fun i => max (h i) 0) θ=strictRankCount n h θ := by
  simp only [strictRankCount,strict_rank_stop_exists,rankAt,rankedValue_positive_part]

theorem effectiveRankLog_positive_part (n : ℕ) (h : Fin n → ℝ) (B Λ y : ℝ) :
    effectiveRankLog n (fun i => max (h i) 0) B Λ y=
      rankPaddedLog n (fun i => max (h i) 0) (effectiveRankCount n h B y) B Λ := by
  simp only [effectiveRankLog,effectiveRankCount,strictRankCount_positive_part]

theorem effective_threshold_in_band (B L H y : ℝ) (hB : 0 ≤ B) (hLH : L ≤ H)
    (hBL : B < Real.exp L)
    (hy : y ∈ Icc (Real.log (Real.exp L-B)) (Real.log (Real.exp H-B))) :
    Real.log (B+Real.exp y) ∈ Icc L H := by
  have hmem : B < B+Real.exp y ∧
      Real.log (B+Real.exp y-B) ∈ Icc (Real.log (Real.exp L-B)) (Real.log (Real.exp H-B)) := by
    simpa only [add_sub_cancel_left,Real.log_exp] using And.intro (by linarith [Real.exp_pos y] : B < B+Real.exp y) hy
  exact ((effective_band_iff (B+Real.exp y) B L H hB hLH hBL).mp hmem).2

/-- The finite pointwise conclusions yield all effective-coordinate estimates
and gain budgets needed by the integral lemma. -/
theorem effective_band_threshold_bounds (n : ℕ) (h : Fin n → ℝ) (B Λ W u C L H : ℝ)
    (hB : 0 ≤ B) (hu : 0 < u) (hC : 0 ≤ C) (hLH : L ≤ H) (hBL : B < Real.exp L)
    (hpeak : ∃ i : Fin n,Real.exp H < rankedValue n h i)
    (hpoint : ∀ x ∈ Icc L H,∀ K : ℕ,ThresholdPrefix n h (Real.exp x) K →
      ThresholdEstimates n h K (Real.exp x) B Λ W u C) :
    ∀ y ∈ Icc (Real.log (Real.exp L-B)) (Real.log (Real.exp H-B)),
      -(2*C*W/u) ≤ Real.exp (Silver.nu*y)*(effectiveRankLog n h B Λ y-Real.log Λ) ∧
      Real.exp (Silver.nu*y)*(effectiveRankLog n h B Λ y-Real.log Λ) ≤ C*W ∧
      -(2*C*W/u) ≤ Real.exp (Silver.nu*y)*(effectiveRankLog n (fun i => max (h i) 0) B Λ y-Real.log Λ) ∧
      Real.exp (Silver.nu*y)*(effectiveRankLog n (fun i => max (h i) 0) B Λ y-Real.log Λ) ≤ C*W := by
  intro y hy
  let θ := B+Real.exp y
  have hθ : 0 < θ := by dsimp [θ]; linarith [Real.exp_pos y]
  have hx := effective_threshold_in_band B L H y hB hLH hBL hy
  have heθ : Real.exp (Real.log θ)=θ := Real.exp_log hθ
  have hcut := hpoint (Real.log θ) hx (strictRankCount n h θ)
    (by rw [heθ]; exact strictRankCount_prefix n h θ)
  rw [heθ] at hcut
  have hK : 1 ≤ strictRankCount n h θ := by
    obtain ⟨i,hi⟩ := hpeak
    have hθH : θ ≤ Real.exp H := (Real.log_le_iff_le_exp hθ).mp hx.2
    have hiK := (strictRankCount_lt_iff n h θ i).mpr (hθH.trans_lt hi)
    omega
  have hh := effective_threshold_estimates n (strictRankCount n h θ) h B Λ W u C y hB hu hC hK hcut
  simpa only [effectiveRankLog,effectiveRankCount,strictRankCount_positive_part,θ] using hh

theorem effective_band_gain_budget (n : ℕ) (h : Fin n → ℝ) (B Λ W u C L H l r : ℝ)
    (hB : 0 ≤ B) (hLH : L ≤ H) (hBL : B < Real.exp L)
    (hl : Real.log (Real.exp L-B) ≤ l) (hr : r ≤ Real.log (Real.exp H-B))
    (hwindow : ∀ a m : ℕ,a+m<n →
      (∀ i : Fin n,a ≤ i.val → i.val ≤ a+m →
        0 < rankedValue n h i ∧ Real.log (rankedValue n h i) ∈ Icc L H) →
      WindowEstimates n h a m B Λ W u C) :
    EffectiveGainBudget n h B Λ l r (C*W) ∧
    EffectiveGainBudget n (fun i => max (h i) 0) B Λ l r (C*W) := by
  have hraw : ∀ a m : ℕ,a+m<n →
      (∀ i : Fin n,a ≤ i.val → i.val ≤ a+m →
        B < rankedValue n h i ∧ Real.log (rankedValue n h i-B) ∈ Icc l r) →
      WindowEstimates n h a m B Λ W u C := by
    intro a m ham hband
    apply hwindow a m ham
    intro i hi hj
    have hb := hband i hi hj
    apply (effective_band_iff _ B L H hB hLH hBL).mp
    exact ⟨hb.1,⟨hl.trans hb.2.1,hb.2.2.trans hr⟩⟩
  constructor
  · intro a m ham hband
    exact (hraw a m ham hband).2.2.1
  · intro a m ham hband
    have hb : ∀ i : Fin n,a ≤ i.val → i.val ≤ a+m →
        B < rankedValue n h i ∧ Real.log (rankedValue n h i-B) ∈ Icc l r := by
      simpa only [rankedValue_positive_part] using hband
    exact (hraw a m ham hb).2.2.2.2

end
end SilverAudit.Bands
