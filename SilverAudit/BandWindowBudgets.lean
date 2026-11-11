-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.BandThresholdBounds

namespace SilverAudit.Bands
open Capacity SignedIntervals Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 2400000

def WindowEstimates (n : ℕ) (h : Fin n → ℝ) (a m : ℕ) (B Λ W u C : ℝ) : Prop :=
  (∑ j ∈ Finset.range (m+1),rankPaddedWeight n h (a+j) B) ≤ C*W*u ∧
  (∑ j ∈ Finset.range (m+1),rankPaddedExcess n h (a+j) B Λ) ≤ C*W ∧
  |∑ j ∈ Finset.range (m+1),rankPaddedWeight n h (a+j) B*rankPaddedGain n h (a+j) B Λ| ≤ C*W ∧
  (∑ j ∈ Finset.range (m+1),rankPaddedExcess n (fun i => max (h i) 0) (a+j) B Λ) ≤ C*W ∧
  |∑ j ∈ Finset.range (m+1),rankPaddedWeight n (fun i => max (h i) 0) (a+j) B*
    rankPaddedGain n (fun i => max (h i) 0) (a+j) B Λ| ≤ C*W

/-- All consecutive portions of a band obey both actual cut budgets, uniformly
along the counterexample sequence and over admissible band scales. -/
theorem band_window_budgets (D : CounterexampleRanks) (α β c1 η : ℝ)
    (hc1 : 0 < c1) (hc1α : c1 < α) (hαβ : α ≤ β) (hη : 0 < η) (hη1 : η < 1) :
    ∃ C : ℝ,0 < C ∧ ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ᶠ k in atTop,
      ∀ u : ℝ,u0 ≤ u → β*u ≤ (1-η)*rankX D k →
      ∀ a m : ℕ,a+m<(D.sequence.schedules k).length →
      (∀ i : Fin (D.sequence.schedules k).length,a ≤ i.val → i.val ≤ a+m →
        0 < rankedValue _ (fun j => (D.sequence.schedules k)[j.val]) i ∧
        Real.log (rankedValue _ (fun j => (D.sequence.schedules k)[j.val]) i) ∈ Icc (α*u) (β*u)) →
      WindowEstimates (D.sequence.schedules k).length (fun j => (D.sequence.schedules k)[j.val]) a m
        (Real.exp (c1*u)) (counterPadding D.sequence k) (rankW D k) u C := by
  obtain ⟨F,hF,u0,hu0,huniform⟩ := uniform_band_conditions D α β c1 η hc1 hc1α hαβ hη hη1
  let M := β-α+Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM : 0 ≤ M := by dsimp [M]; linarith
  obtain ⟨C,hC,hwindow⟩ := pointwise_window_budgets F M hF hM
  refine ⟨C,hC,u0,hu0,?_⟩
  filter_upwards [huniform] with k hk
  obtain ⟨hW,hterminal,herror,hbands⟩ := hk
  intro u hu humargin a m ham hraw
  obtain ⟨hB,hphi,hthresholds⟩ := hbands u hu humargin
  let n := (D.sequence.schedules k).length
  let h : Fin n → ℝ := fun j => (D.sequence.schedules k)[j.val]
  let B := Real.exp (c1*u)
  let Λ := counterPadding D.sequence k
  let W := rankW D k
  let r := (D.rank k).val
  have hu1 : 1 ≤ u := hu0.trans hu
  have hup : 0 < u := by linarith
  have ha : a<n := by omega
  have hfirst := hraw ⟨a,ha⟩ le_rfl (by change a ≤ a+m; omega)
  have hfirstscale := hthresholds (Real.log (rankedValue n h ⟨a,ha⟩)) hfirst.2
  rw [Real.exp_log hfirst.1] at hfirstscale
  have hra : r<a := by
    by_contra hn
    have har : a ≤ r := le_of_not_gt hn
    have hanti := rankedValue_antitone n h (show (⟨a,ha⟩ : Fin n) ≤ D.rank k from har)
    change rankHeight D k ≤ rankedValue n h ⟨a,ha⟩ at hanti
    exact not_le_of_gt hfirstscale.2.2.1 hanti
  have henv : ∀ i : Fin n,r ≤ i.val → ((i.val : ℝ)+1)*(rankedValue n h i)^Silver.nu ≤ W := by
    intro i hi
    exact D.maximal k i ((D.after_prefix k).trans hi)
  have hLH : α*u-Real.log 2 ≤ β*u := by nlinarith
  have hwidth : β*u-(α*u-Real.log 2) ≤ M*u := by
    dsimp [M]
    nlinarith
  have heffective : ∀ i : Fin n,a ≤ i.val → i.val ≤ a+m →
      2*B ≤ rankedValue n h i ∧ rankedValue n h i ≤ Λ ∧
      Real.log (rankedValue n h i-B) ∈ Icc (α*u-Real.log 2) (β*u) := by
    intro i hi hj
    have hrawi := hraw i hi hj
    have hiScale := hthresholds (Real.log (rankedValue n h i)) hrawi.2
    rw [Real.exp_log hrawi.1] at hiScale
    exact ⟨hiScale.1,hiScale.2.1,hiScale.2.2.2⟩
  have hs : List.ofFn h=D.sequence.schedules k := List.ofFn_getElem
  exact hwindow n r a m h B Λ W u (α*u-Real.log 2) (β*u) hra ham hB hW hu1 hterminal
    hLH hwidth henv heffective hphi (by simpa only [hs] using herror)

end
end SilverAudit.Bands
