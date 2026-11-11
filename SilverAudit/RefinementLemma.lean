-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.EffectiveRefinementBounds

namespace SilverAudit.Bands
open Capacity SignedIntervals Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 3000000

/-- The full refinement lemma for actual minimizing signed gap refinements,
including the pointwise arc-mismatch budget and its density-weighted integral. -/
theorem refinement_lemma (D : CounterexampleRanks) (α β c1 η : ℝ)
    (hc1 : 0 < c1) (hc1α : c1 < α) (hαβ : α ≤ β) (hη : 0 < η) (hη1 : η < 1) :
    ∃ C : ℝ,0 < C ∧ ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ᶠ k in atTop,
      ∀ u : ℝ,u0 ≤ u → β*u ≤ (1-η)*rankX D k →
      let n := (D.sequence.schedules k).length
      let h : Fin n → ℝ := fun j => (D.sequence.schedules k)[j.val]
      let B := Real.exp (c1*u)
      let Λ := counterPadding D.sequence k
      (∀ y ∈ Icc (Real.log (Real.exp (α*u)-B)) (Real.log (Real.exp (β*u)-B)),
        effectiveRefinementBudget n h B Λ y ≤ effectiveRankLog n h B Λ y-Real.log Λ+
          (C/u)*((effectiveRankCount n h B y : ℝ)+1)) ∧
      (∀ l r : ℝ,Real.log (Real.exp (α*u)-B) ≤ l → l ≤ r →
        r ≤ Real.log (Real.exp (β*u)-B) →
        (∫ y in l..r,Real.exp (Silver.nu*y)*effectiveRefinementBudget n h B Λ y) ≤ C*rankW D k) := by
  obtain ⟨I,hI,u1,hu1,hintegral⟩ := integrated_lemma D α β c1 η hc1 hc1α hαβ hη hη1
  obtain ⟨P,hP,u2,hu2,hpoint⟩ := pointwise_lemma D α β c1 η hc1 hc1α hαβ hη hη1
  obtain ⟨F,hF,u3,hu3,huniform⟩ := uniform_band_conditions D α β c1 η hc1 hc1α hαβ hη hη1
  let M := β-α+Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM : 0 < M := by dsimp [M]; linarith
  let C := F+I+2*F*M+1
  have hC : 0 < C := by dsimp [C]; positivity
  have hFC : F ≤ C := by
    have hh : 0 ≤ 2*F*M := by positivity
    dsimp [C]
    linarith
  have hIC : I+2*F*M ≤ C := by dsimp [C]; linarith
  let u0 := max u1 (max u2 u3)
  have hu0 : 1 ≤ u0 := hu1.trans (le_max_left _ _)
  refine ⟨C,hC,u0,hu0,?_⟩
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
  have hΛ : 2 ≤ Λ := by have hh := D.padding_large k; dsimp [Λ]; linarith
  have hlow := hthreshold (α*u) ⟨le_rfl,hLH⟩
  have hhigh := hthreshold (β*u) ⟨hLH,le_rfl⟩
  have hBL : B < Real.exp (α*u) := by dsimp [B]; linarith [hlow.1]
  have hpeak : ∃ i : Fin n,Real.exp (β*u) < rankedValue n h i := ⟨D.rank k,hhigh.2.2.1⟩
  have hraw : List.ofFn h=D.sequence.schedules k := List.ofFn_getElem
  have hbounds := effective_refinement_band_bounds n h B Λ (rankW D k) u F P (α*u) (β*u)
    hB hΛ hup hF.le hLH hBL hpeak hthresholdPoint hphi (by simpa only [hraw] using herror)
  have hloglow := effective_log_threshold_bounds (α*u) B (Real.exp_nonneg _) hlow.1
  have hloghigh := effective_log_threshold_bounds (β*u) B (Real.exp_nonneg _) hhigh.1
  refine ⟨?_,?_⟩
  · intro y hy
    have hb := (hbounds y hy).1
    have hcoeff := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hFC hup.le)
      (by positivity : 0 ≤ (effectiveRankCount n h B y : ℝ)+1)
    linarith
  · intro l r hl hlr hr
    have hwidth : r-l ≤ M*u := by dsimp [M]; nlinarith [hloglow.1,hloghigh.2]
    have hpositive := (hi u hu1' hmargin l r hl hlr hr).1
    have hf := refinement_integral_finite n h B Λ l r u (rankW D k) F I M hlr hup hF.le hW.le
      hwidth hpositive (fun y hy => (hbounds y ⟨hl.trans hy.1,hy.2.trans hr⟩).2)
    exact hf.trans (mul_le_mul_of_nonneg_right hIC hW.le)

end
end SilverAudit.Bands
