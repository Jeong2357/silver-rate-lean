-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.EffectiveBandThreshold

namespace SilverAudit.Bands
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2400000

theorem EffectiveGainBudget.mono {n : ℕ} {h : Fin n → ℝ} {B Λ L H A D : ℝ}
    (hh : EffectiveGainBudget n h B Λ L H A) (hAD : A ≤ D) :
    EffectiveGainBudget n h B Λ L H D := by
  intro a m ham hband
  exact (hh a m ham hband).trans hAD

/-- A finite integrated estimate for both actual mass conventions, obtained
from the proved threshold and window conclusions. -/
theorem integrated_band_finite (n : ℕ) (h : Fin n → ℝ) (B Λ W u C L H l r M : ℝ)
    (hB : 0 ≤ B) (hu : 0 < u) (hC : 0 ≤ C) (hW : 0 ≤ W) (hLH : L ≤ H)
    (hBL : B < Real.exp L) (hl : Real.log (Real.exp L-B) ≤ l)
    (hr : r ≤ Real.log (Real.exp H-B)) (hlr : l ≤ r) (hwidth : r-l ≤ M*u)
    (hpeak : ∃ i : Fin n,Real.exp H < rankedValue n h i)
    (hpoint : ∀ x ∈ Icc L H,∀ K : ℕ,ThresholdPrefix n h (Real.exp x) K →
      ThresholdEstimates n h K (Real.exp x) B Λ W u C)
    (hwindow : ∀ a m : ℕ,a+m<n →
      (∀ i : Fin n,a ≤ i.val → i.val ≤ a+m →
        0 < rankedValue n h i ∧ Real.log (rankedValue n h i) ∈ Icc L H) →
      WindowEstimates n h a m B Λ W u C) :
    (∫ y in l..r,Real.exp (Silver.nu*y)*max (effectiveRankLog n h B Λ y-Real.log Λ) 0) ≤
      (4*C/Silver.nu+2*C*M)*W ∧
    (∫ y in l..r,Real.exp (Silver.nu*y)*max
      (effectiveRankLog n (fun i => max (h i) 0) B Λ y-Real.log Λ) 0) ≤
      (4*C/Silver.nu+2*C*M)*W := by
  have hpoint' := effective_band_threshold_bounds n h B Λ W u C L H hB hu hC hLH hBL hpeak hpoint
  have hgains := effective_band_gain_budget n h B Λ W u C L H l r hB hLH hBL hl hr hwindow
  have hscale : C*W ≤ (2*C)*W := by nlinarith
  have hC' : 0 ≤ 2*C := mul_nonneg (by norm_num) hC
  have hrband : r ∈ Icc (Real.log (Real.exp L-B)) (Real.log (Real.exp H-B)) := ⟨hl.trans hlr,hr⟩
  have hb := rank_integral_budget n h B Λ l r (2*C) W u M hlr hC' hW hu hwidth
    (hgains.1.mono hscale) ((hpoint' r hrband).2.1.trans hscale) (by
      intro y hy
      have hf := (hpoint' y ⟨hl.trans hy.1,hy.2.trans hr⟩).1
      simpa only [mul_assoc] using hf)
  have hp := rank_integral_budget n (fun i => max (h i) 0) B Λ l r (2*C) W u M hlr hC' hW hu hwidth
    (hgains.2.mono hscale) ((hpoint' r hrband).2.2.2.trans hscale) (by
      intro y hy
      have hf := (hpoint' y ⟨hl.trans hy.1,hy.2.trans hr⟩).2.2.1
      simpa only [mul_assoc] using hf)
  have hid : 2*(2*C)/Silver.nu+(2*C)*M=4*C/Silver.nu+2*C*M := by ring
  rw [hid] at hb hp
  exact ⟨hb,hp⟩

end
end SilverAudit.Bands
