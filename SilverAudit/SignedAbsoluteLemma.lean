-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.SignedAbsoluteBandFinite

namespace SilverAudit.Bands
open Capacity SignedIntervals Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 3400000

/-- The signed half of the source absolute-gain lemma, uniformly over the
actual counterexample sequence and every interval with the required margin. -/
theorem signed_absolute_lemma (D : CounterexampleRanks) (α β c1 θ : ℝ)
    (hc1 : 0 < c1) (hc1α : c1 < α) (hαβ : α ≤ β) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ K : ℝ,0 < K ∧ ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ᶠ k in atTop,
      ∀ u : ℝ,u0 ≤ u → β*u ≤ (1-θ)*rankX D k →
      let xs := D.sequence.schedules k
      let B := Real.exp (c1*u)
      let Λ := counterPadding D.sequence k
      ∀ l r : ℝ,Real.log (Real.exp (α*u)-B) ≤ l → l ≤ r →
        r+Real.log Silver.rho ≤ Real.log (Real.exp (β*u)-B) →
        (∑ p ∈ (cartesianTree xs).effectiveVertexBand B l r,
          (cartesianTree xs).effectiveWeight B p*|(cartesianTree xs).splitGain p B Λ|) ≤ K*rankW D k := by
  obtain ⟨P,hP,u1,hu1,hpoint⟩ := pointwise_lemma D α β c1 θ hc1 hc1α hαβ hθ hθ1
  obtain ⟨F,hF,u2,hu2,huniform⟩ := uniform_band_conditions D α β c1 θ hc1 hc1α hαβ hθ hθ1
  obtain ⟨I,hI,u3,hu3,hrefine⟩ := refinement_lemma D α β c1 θ hc1 hc1α hαβ hθ hθ1
  obtain ⟨K,hK,hfinite⟩ := signed_absolute_band_finite F P I hF hP hI
  let u0 := max u1 (max u2 u3)
  have hu0 : 1 ≤ u0 := hu1.trans (le_max_left _ _)
  refine ⟨K,hK,u0,hu0,?_⟩
  filter_upwards [hpoint,huniform,hrefine] with k hp hs hr
  obtain ⟨hW,hterminal,herror,hscale⟩ := hs
  intro u hu hmargin
  have hu1' : u1 ≤ u := (le_max_left _ _).trans hu
  have hu2' : u2 ≤ u := (le_max_left u2 u3).trans ((le_max_right u1 (max u2 u3)).trans hu)
  have hu3' : u3 ≤ u := (le_max_right u2 u3).trans ((le_max_right u1 (max u2 u3)).trans hu)
  have hup : 0 < u := by linarith [hu1.trans hu1']
  have hLH : α*u ≤ β*u := mul_le_mul_of_nonneg_right hαβ hup.le
  obtain ⟨hB,hphi,hthreshold⟩ := hscale u hu2' hmargin
  obtain ⟨hthresholdPoint,hfull,hwindow⟩ := hp u hu1' hmargin
  have hRefIntegral := (hr u hu3' hmargin).2
  let xs := D.sequence.schedules k
  let B := Real.exp (c1*u)
  let Λ := counterPadding D.sequence k
  have hlow := hthreshold (α*u) ⟨le_rfl,hLH⟩
  have hhigh := hthreshold (β*u) ⟨hLH,le_rfl⟩
  have hBL : B < Real.exp (α*u) := by dsimp [B]; linarith [hlow.1]
  have hpeak : ∃ i : Fin xs.length,Real.exp (β*u) < rankedValue xs.length (fun j => xs[j.val]) i :=
    ⟨D.rank k,hhigh.2.2.1⟩
  have hΛ : 0 ≤ Λ := by have hh := D.padding_large k; dsimp [Λ]; linarith
  have hω : 0 < Real.log Silver.rho := Real.log_pos (by linarith [Silver.rho_bounds.1])
  dsimp only
  intro l r hl hlr hrUpper
  apply hfinite xs B Λ (rankW D k) u (α*u) (β*u) l r hB hΛ hW hup hLH hBL hl hlr hrUpper
    hpeak hphi hthresholdPoint hfull hwindow
  exact hRefIntegral (l+Real.log Silver.rho/4) (r+Real.log Silver.rho/2)
    (by linarith) (by linarith) (by linarith)

end
end SilverAudit.Bands
