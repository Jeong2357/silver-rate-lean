-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.PositiveAbsoluteLemma

namespace SilverAudit.Bands
open Capacity SignedIntervals Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2800000

/-- The full absolute-gain lemma with one uniform constant, on the actual
original Cartesian vertices and both literal signed and positive-mass gains.
It holds with the smaller fixed shadow margin, hence also with the source's
additional nonnegative sliding-window margin. -/
theorem absolute_gain_lemma (D : CounterexampleRanks) (α β c1 θ : ℝ)
    (hc1 : 0 < c1) (hc1α : c1 < α) (hαβ : α ≤ β) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ,0 < C ∧ ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ᶠ k in atTop,
      ∀ u : ℝ,u0 ≤ u → β*u ≤ (1-θ)*rankX D k →
      let xs := D.sequence.schedules k
      let B := Real.exp (c1*u)
      let Λ := counterPadding D.sequence k
      ∀ l r : ℝ,Real.log (Real.exp (α*u)-B) ≤ l → l ≤ r →
        r+Real.log Silver.rho ≤ Real.log (Real.exp (β*u)-B) →
        (∑ p ∈ (cartesianTree xs).effectiveVertexBand B l r,
          (cartesianTree xs).effectiveWeight B p*|(cartesianTree xs).splitGain p B Λ|) ≤ C*rankW D k ∧
        (∑ p ∈ (cartesianTree xs).effectiveVertexBand B l r,
          (cartesianTree xs).effectiveWeight B p*|(cartesianTree xs).positiveGain p B Λ|) ≤ C*rankW D k := by
  obtain ⟨P,hP,u1,hu1,hsigned⟩ := signed_absolute_lemma D α β c1 θ hc1 hc1α hαβ hθ hθ1
  obtain ⟨Q,hQ,u2,hu2,hpositive⟩ := positive_absolute_lemma D α β c1 θ hc1 hc1α hαβ hθ hθ1
  let C := P+Q+1
  have hC : 0 < C := by dsimp [C]; linarith
  have hPC : P ≤ C := by dsimp [C]; linarith
  have hQC : Q ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC,max u1 u2,hu1.trans (le_max_left _ _),?_⟩
  filter_upwards [hsigned,hpositive,rankHeight_eventually_positive D] with k hs hp hh
  intro u hu hmargin
  dsimp only
  intro l r hl hlr hr
  have hW : 0 < rankW D k := mul_pos (by positivity) (Real.rpow_pos_of_pos hh _)
  exact ⟨(hs u ((le_max_left _ _).trans hu) hmargin l r hl hlr hr).trans
      (mul_le_mul_of_nonneg_right hPC hW.le),
    (hp u ((le_max_right _ _).trans hu) hmargin l r hl hlr hr).trans
      (mul_le_mul_of_nonneg_right hQC hW.le)⟩

end
end SilverAudit.Bands
