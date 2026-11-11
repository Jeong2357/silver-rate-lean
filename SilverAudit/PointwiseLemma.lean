-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.EffectiveBandCoordinates

namespace SilverAudit.Bands
open Capacity SignedIntervals Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 2400000

theorem ThresholdEstimates.mono {n K : ℕ} {h : Fin n → ℝ} {θ B Λ W u C D : ℝ}
    (hh : ThresholdEstimates n h K θ B Λ W u C) (hCD : C ≤ D)
    (hW : 0 ≤ W) (hθ : 0 ≤ θ) (hu : 0 ≤ u) :
    ThresholdEstimates n h K θ B Λ W u D := by
  have hCW := mul_le_mul_of_nonneg_right hCD hW
  have htail := mul_le_mul_of_nonneg_right hCW (Real.rpow_nonneg hθ (1-Silver.nu))
  have hlog := mul_le_mul_of_nonneg_right hCW (Real.rpow_nonneg hθ (-Silver.nu))
  have hfloor := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCD hu)
    (by positivity : 0 ≤ (K : ℝ)+1)
  exact ⟨hh.1,hh.2.1.trans htail,hh.2.2.1.trans hCW,
    ⟨by linarith [hh.2.2.2.1.1],hh.2.2.2.1.2.trans hlog⟩,hh.2.2.2.2.1.trans hCW,
    ⟨by linarith [hh.2.2.2.2.2.1],hh.2.2.2.2.2.2.trans hlog⟩⟩

theorem WindowEstimates.mono {n a m : ℕ} {h : Fin n → ℝ} {B Λ W u C D : ℝ}
    (hh : WindowEstimates n h a m B Λ W u C) (hCD : C ≤ D) (hW : 0 ≤ W) (hu : 0 ≤ u) :
    WindowEstimates n h a m B Λ W u D := by
  have hCW := mul_le_mul_of_nonneg_right hCD hW
  exact ⟨hh.1.trans (mul_le_mul_of_nonneg_right hCW hu),hh.2.1.trans hCW,
    hh.2.2.1.trans hCW,hh.2.2.2.1.trans hCW,hh.2.2.2.2.trans hCW⟩

/-- All conclusions of the paper's pointwise lemma, with one uniform constant
and the actual signed/positive cut states, including partial chronological ties. -/
theorem pointwise_lemma (D : CounterexampleRanks) (α β c1 η : ℝ)
    (hc1 : 0 < c1) (hc1α : c1 < α) (hαβ : α ≤ β) (hη : 0 < η) (hη1 : η < 1) :
    ∃ C : ℝ,0 < C ∧ ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ᶠ k in atTop,
      ∀ u : ℝ,u0 ≤ u → β*u ≤ (1-η)*rankX D k →
      let n := (D.sequence.schedules k).length
      let h : Fin n → ℝ := fun j => (D.sequence.schedules k)[j.val]
      let B := Real.exp (c1*u)
      let Λ := counterPadding D.sequence k
      let W := rankW D k
      (∀ x ∈ Icc (α*u) (β*u),∀ K : ℕ,ThresholdPrefix n h (Real.exp x) K →
        ThresholdEstimates n h K (Real.exp x) B Λ W u C) ∧
      FullBandEstimates n h (α*u) (β*u) B Λ W u C ∧
      (∀ a m : ℕ,a+m<n →
        (∀ i : Fin n,a ≤ i.val → i.val ≤ a+m →
          0 < rankedValue n h i ∧ Real.log (rankedValue n h i) ∈ Icc (α*u) (β*u)) →
        WindowEstimates n h a m B Λ W u C) := by
  obtain ⟨P,hP,u1,hu1,hpoint⟩ := band_threshold_bounds D α β c1 η hc1 hc1α hαβ hη hη1
  obtain ⟨Q,hQ,u2,hu2,hwindow⟩ := band_window_budgets D α β c1 η hc1 hc1α hαβ hη hη1
  let C := P+Q+1
  have hC : 0 < C := by dsimp [C]; linarith
  have hPC : P ≤ C := by dsimp [C]; linarith
  have hQC : Q ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC,max u1 u2,hu1.trans (le_max_left _ _),?_⟩
  filter_upwards [hpoint,hwindow,rankHeight_eventually_positive D] with k hp hw hh
  intro u hu hmargin
  have hup : 0 ≤ u := by linarith [hu1.trans ((le_max_left u1 u2).trans hu)]
  have hW : 0 < rankW D k := mul_pos (by positivity) (Real.rpow_pos_of_pos hh _)
  have hp' := hp u ((le_max_left _ _).trans hu) hmargin
  have hw' := hw u ((le_max_right _ _).trans hu) hmargin
  have hwC : ∀ a m : ℕ,a+m<(D.sequence.schedules k).length →
      (∀ i : Fin (D.sequence.schedules k).length,a ≤ i.val → i.val ≤ a+m →
        0 < rankedValue _ (fun j => (D.sequence.schedules k)[j.val]) i ∧
        Real.log (rankedValue _ (fun j => (D.sequence.schedules k)[j.val]) i) ∈ Icc (α*u) (β*u)) →
      WindowEstimates _ (fun j => (D.sequence.schedules k)[j.val]) a m
        (Real.exp (c1*u)) (counterPadding D.sequence k) (rankW D k) u C := by
    intro a m ham hband
    exact (hw' a m ham hband).mono hQC hW.le hup
  refine ⟨?_,windowEstimates_full_band _ _ _ _ _ _ _ _ _ (mul_nonneg hC.le hW.le) hup hwC,hwC⟩
  intro x hx K hK
  exact (hp' x hx K hK).mono hPC hW.le (Real.exp_nonneg _) hup

end
end SilverAudit.Bands
