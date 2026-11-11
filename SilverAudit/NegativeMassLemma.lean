-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.NegativeMassFinite

namespace SilverAudit.Bands
open Capacity SignedIntervals Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2800000

/-- The source negative-mass budget, for the literal sum over all actual gaps. -/
theorem negative_mass_lemma (D : CounterexampleRanks) (α β c1 η : ℝ)
    (hc1 : 0 < c1) (hc1α : c1 < α) (hαβ : α ≤ β) (hη : 0 < η) (hη1 : η < 1) :
    ∃ K : ℝ,0 < K ∧ ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ᶠ k in atTop,
      ∀ u : ℝ,u0 ≤ u → β*u ≤ (1-η)*rankX D k →
      let n := (D.sequence.schedules k).length
      let h : Fin n → ℝ := fun j => (D.sequence.schedules k)[j.val]
      let B := Real.exp (c1*u)
      let Λ := counterPadding D.sequence k
      ∀ l r : ℝ,Real.log (Real.exp (α*u)-B) ≤ l → l ≤ r →
        r ≤ Real.log (Real.exp (β*u)-B) →
        (∫ y in l..r,Real.exp (Silver.nu*y)*effectiveMassDeficit n h B Λ y) ≤ K*rankW D k := by
  obtain ⟨I,hI,u1,hu1,hintegral⟩ := integrated_lemma D α β c1 η hc1 hc1α hαβ hη hη1
  obtain ⟨C,hC,u2,hu2,hpoint⟩ := pointwise_lemma D α β c1 η hc1 hc1α hαβ hη hη1
  obtain ⟨F,hF,u3,hu3,huniform⟩ := uniform_band_conditions D α β c1 η hc1 hc1α hαβ hη hη1
  let M := β-α+Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM : 0 < M := by dsimp [M]; linarith
  let K := I+2*C*M
  have hK : 0 < K := by dsimp [K]; positivity
  let u0 := max u1 (max u2 u3)
  have hu0 : 1 ≤ u0 := hu1.trans (le_max_left _ _)
  refine ⟨K,hK,u0,hu0,?_⟩
  filter_upwards [hintegral,hpoint,huniform] with k hi hp hs
  obtain ⟨hW,hterminal,herror,hscale⟩ := hs
  intro u hu hmargin
  have hu1' : u1 ≤ u := (le_max_left _ _).trans hu
  have hu2' : u2 ≤ u := (le_max_left u2 u3).trans ((le_max_right u1 (max u2 u3)).trans hu)
  have hu3' : u3 ≤ u := (le_max_right u2 u3).trans ((le_max_right u1 (max u2 u3)).trans hu)
  have huone : 1 ≤ u := hu1.trans hu1'
  have hup : 0 < u := by linarith
  have hLH : α*u ≤ β*u := mul_le_mul_of_nonneg_right hαβ hup.le
  obtain ⟨hB,hphi,hthreshold⟩ := hscale u hu3' hmargin
  obtain ⟨hthresholdPoint,hfull,hwindow⟩ := hp u hu2' hmargin
  let n := (D.sequence.schedules k).length
  let h : Fin n → ℝ := fun j => (D.sequence.schedules k)[j.val]
  let B := Real.exp (c1*u)
  let Λ := counterPadding D.sequence k
  have hlow := hthreshold (α*u) ⟨le_rfl,hLH⟩
  have hhigh := hthreshold (β*u) ⟨hLH,le_rfl⟩
  have hBL : B < Real.exp (α*u) := by dsimp [B]; linarith [hlow.1]
  have hpeak : ∃ i : Fin n,Real.exp (β*u) < rankedValue n h i := ⟨D.rank k,hhigh.2.2.1⟩
  have heffective := effective_band_threshold_bounds n h B Λ (rankW D k) u C (α*u) (β*u)
    (Real.exp_nonneg _) hup hC.le hLH hBL hpeak hthresholdPoint
  have hloglow := effective_log_threshold_bounds (α*u) B (Real.exp_nonneg _) hlow.1
  have hloghigh := effective_log_threshold_bounds (β*u) B (Real.exp_nonneg _) hhigh.1
  dsimp only
  intro l r hl hlr hr
  have hwidth : r-l ≤ M*u := by dsimp [M]; nlinarith [hloglow.1,hloghigh.2]
  have hpositive := (hi u hu1' hmargin l r hl hlr hr).2
  exact negative_mass_finite n h B Λ l r u (rankW D k) (2*C) I M
    (Real.exp_pos _) (by have hh := D.padding_large k; dsimp [Λ]; linarith) hlr hup
    (by positivity) hW.le hwidth hpositive (by
      intro y hy
      have hf := (heffective y ⟨hl.trans hy.1,hy.2.trans hr⟩).1
      simpa only [mul_assoc] using hf)

end
end SilverAudit.Bands
