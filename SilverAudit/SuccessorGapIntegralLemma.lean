-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.BandFrontierCount

namespace SilverAudit.Tiles
open Bands Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 7500000

/-- Source tiles-successor-integral, uniformly for the literal actual
threshold cuts. Every failure is charged to an initial gap or to a
proved small exceptional parent/root family. -/
theorem successor_gap_integral_lemma (D : CounterexampleRanks) (ξ c1 θ a : ℝ)
    (hξ : 0<ξ) (hc1 : 0<c1) (hc1small : c1<1/16) (hθ : 0<θ) (hθ1 : θ<1) (ha : 0<a) :
    ∃ ell C : ℝ,0<ell ∧ 0<C ∧ ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ᶠ k in atTop,
      ∀ u : ℝ,u0 ≤ u → (1+3*ξ)*u ≤ (1-θ)*rankX D k →
      let T := cartesianTree (D.sequence.schedules k)
      let B := Real.exp (c1*u)
      let Λ := counterPadding D.sequence k
      let η := u^(-a)
      ∀ l r : ℝ,Real.log (Real.exp (u/4)-B) ≤ l → l ≤ r →
        r ≤ Real.log (Real.exp ((1+2*ξ)*u)-B) →
        (∫ y in l..r,Real.exp (Silver.nu*y)*
          (badSuccessorGaps T (T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η) B η ell y).card) ≤
            C*rankW D k*u^(2*a) := by
  obtain ⟨ell,Ce,hell,hCe,ue,hue,he⟩ := gap_exception_weight_lemma D ξ c1 θ a hξ hc1 hc1small hθ hθ1 ha
  obtain ⟨uf,huf,hf⟩ := band_frontier_count D ξ c1 θ hξ hc1 hc1small hθ hθ1
  let Cs := shadowMass Silver.nu 0 ell
  have hCs : 0<Cs := shadowMass_positive _ _ _ Silver.nu_positive hell
  have hν : 0<Silver.nu := Silver.nu_positive
  let C := 2/Silver.nu+(2/Silver.nu)*Ce+Cs*Ce+1
  have hC : 0<C := by dsimp only [C]; positivity
  let u0 := max ue uf
  refine ⟨ell,C,hell,hC,u0,hue.trans (le_max_left _ _),?_⟩
  filter_upwards [he,hf] with k hek hfk
  intro u hu hmargin
  have hue' : ue ≤ u := (le_max_left _ _).trans hu
  have huf' : uf ≤ u := (le_max_right _ _).trans hu
  have hu1 : 1 ≤ u := hue.trans hue'
  obtain ⟨hB,hW,hcount⟩ := hfk u huf' hmargin
  have hpow : 1 ≤ u^(2*a) := Real.one_le_rpow hu1 (by linarith)
  dsimp only
  intro l r hl hlr hr
  let T := cartesianTree (D.sequence.schedules k)
  let B := Real.exp (c1*u)
  let Λ := counterPadding D.sequence k
  let η := u^(-a)
  let W := rankW D k
  obtain ⟨hP,hR⟩ := hek u hue' hmargin l r hl hlr hr
  have hfinite := bad_gap_integral_finite T (cartesianTree_valid _) B Λ η l r ell (by linarith) hlr hell.le
  have hcountR := hcount r ⟨hl.trans hlr,hr⟩
  have hInitial : (Real.exp (Silver.nu*r)/Silver.nu)*(T.frontierPaths (B+Real.exp r)).card ≤ (2/Silver.nu)*W := by
    have hh : (Real.exp (Silver.nu*r)*(T.frontierPaths (B+Real.exp r)).card)/Silver.nu ≤ (2*W)/Silver.nu :=
      div_le_div_of_nonneg_right hcountR Silver.nu_positive.le
    rw [show (Real.exp (Silver.nu*r)/Silver.nu)*(T.frontierPaths (B+Real.exp r)).card=
      (Real.exp (Silver.nu*r)*(T.frontierPaths (B+Real.exp r)).card)/Silver.nu by ring,
      show (2/Silver.nu)*W=(2*W)/Silver.nu by ring]
    exact hh
  have hInitialPow : (2/Silver.nu)*W ≤ (2/Silver.nu)*W*u^(2*a) :=
    le_mul_of_one_le_right (mul_nonneg (div_nonneg (by norm_num) Silver.nu_positive.le) hW.le) hpow
  have hPscale := mul_le_mul_of_nonneg_left hP (div_nonneg (by norm_num : (0:ℝ) ≤ 2) Silver.nu_positive.le)
  have hRscale := mul_le_mul_of_nonneg_left hR hCs.le
  have hWp : 0 ≤ W*u^(2*a) := mul_nonneg hW.le (Real.rpow_nonneg (by linarith : 0 ≤ u) _)
  change _ ≤ C*W*u^(2*a)
  dsimp only [C]
  change (∫ y in l..r,Real.exp (Silver.nu*y)*
    (badSuccessorGaps T (T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η) B η ell y).card) ≤
      (Real.exp (Silver.nu*r)/Silver.nu)*(T.frontierPaths (B+Real.exp r)).card+
        (2/Silver.nu)*(∑ p ∈ birthExceptions T B Λ η l r ell,T.effectiveWeight B p)+
        Cs*(∑ p ∈ successorExceptions T B Λ η l r ell,T.effectiveWeight B p) at hfinite
  nlinarith only [hfinite,hInitial,hInitialPow,hPscale,hRscale,hWp]

end
end SilverAudit.Tiles
