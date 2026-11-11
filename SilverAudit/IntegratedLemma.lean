-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.IntegratedBandFinite

namespace SilverAudit.Bands
open Capacity SignedIntervals Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2800000

/-- The full integrated lemma, uniformly in the actual counterexample sequence.
The bound holds for every subinterval of the enlarged effective band, so also
for each interval satisfying the source's additional sliding-window inclusion. -/
theorem integrated_lemma (D : CounterexampleRanks) (α β c1 η : ℝ)
    (hc1 : 0 < c1) (hc1α : c1 < α) (hαβ : α ≤ β) (hη : 0 < η) (hη1 : η < 1) :
    ∃ K : ℝ,0 < K ∧ ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ᶠ k in atTop,
      ∀ u : ℝ,u0 ≤ u → β*u ≤ (1-η)*rankX D k →
      let n := (D.sequence.schedules k).length
      let h : Fin n → ℝ := fun j => (D.sequence.schedules k)[j.val]
      let B := Real.exp (c1*u)
      let Λ := counterPadding D.sequence k
      ∀ l r : ℝ,Real.log (Real.exp (α*u)-B) ≤ l → l ≤ r →
        r ≤ Real.log (Real.exp (β*u)-B) →
        (∫ y in l..r,Real.exp (Silver.nu*y)*max (effectiveRankLog n h B Λ y-Real.log Λ) 0) ≤ K*rankW D k ∧
        (∫ y in l..r,Real.exp (Silver.nu*y)*max
          (effectiveRankLog n (fun i => max (h i) 0) B Λ y-Real.log Λ) 0) ≤ K*rankW D k := by
  obtain ⟨C,hC,u1,hu1,hpoint⟩ := pointwise_lemma D α β c1 η hc1 hc1α hαβ hη hη1
  obtain ⟨F,hF,u2,hu2,huniform⟩ := uniform_band_conditions D α β c1 η hc1 hc1α hαβ hη hη1
  let M := β-α+Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM : 0 < M := by dsimp [M]; linarith
  let K := 4*C/Silver.nu+2*C*M
  have hK : 0 < K := by have hν := Silver.nu_positive; dsimp [K]; positivity
  refine ⟨K,hK,max u1 u2,hu1.trans (le_max_left _ _),?_⟩
  filter_upwards [hpoint,huniform] with k hp hs
  obtain ⟨hW,hterminal,herror,hscale⟩ := hs
  intro u hu hmargin
  have hu1' : u1 ≤ u := (le_max_left _ _).trans hu
  have hu2' : u2 ≤ u := (le_max_right _ _).trans hu
  have huone : 1 ≤ u := hu1.trans hu1'
  have hup : 0 < u := by linarith
  have hLH : α*u ≤ β*u := mul_le_mul_of_nonneg_right hαβ hup.le
  obtain ⟨hB,hphi,hthreshold⟩ := hscale u hu2' hmargin
  obtain ⟨hthresholdPoint,hfull,hwindow⟩ := hp u hu1' hmargin
  let n := (D.sequence.schedules k).length
  let h : Fin n → ℝ := fun j => (D.sequence.schedules k)[j.val]
  let B := Real.exp (c1*u)
  let Λ := counterPadding D.sequence k
  have hlow := hthreshold (α*u) ⟨le_rfl,hLH⟩
  have hhigh := hthreshold (β*u) ⟨hLH,le_rfl⟩
  have hBL : B < Real.exp (α*u) := by dsimp [B]; linarith [hlow.1]
  have hpeak : ∃ i : Fin n,Real.exp (β*u) < rankedValue n h i :=
    ⟨D.rank k,hhigh.2.2.1⟩
  have hloglow := effective_log_threshold_bounds (α*u) B (Real.exp_nonneg _) hlow.1
  have hloghigh := effective_log_threshold_bounds (β*u) B (Real.exp_nonneg _) hhigh.1
  dsimp only
  intro l r hl hlr hr
  have hwidth : r-l ≤ M*u := by
    dsimp [M]
    nlinarith [hloglow.1,hloghigh.2]
  exact integrated_band_finite n h B Λ (rankW D k) u C (α*u) (β*u) l r M
    (Real.exp_nonneg _) hup hC.le hW.le hLH hBL hl hr hlr hwidth hpeak hthresholdPoint hwindow

end
end SilverAudit.Bands
