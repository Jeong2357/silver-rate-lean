-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.DelayedBandFinite

namespace SilverAudit.Bands
open Capacity SignedIntervals Silver Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 4600000

/-- The source delayed-band lemma, uniformly over actual counterexample
bands and their effective subintervals. The delayed-child predicate uses
the literal positive effective child height, also covering empty children. -/
theorem delayed_band_lemma (D : CounterexampleRanks) (α β c1 θ : ℝ)
    (hc1 : 0<c1) (hcα : c1<α) (hαβ : α ≤ β) (hθ : 0<θ) (hθ1 : θ<1) :
    ∃ ell δ C : ℝ,0<ell ∧ 0<δ ∧ 0<C ∧ ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ᶠ k in atTop,
      ∀ u : ℝ,u0 ≤ u → β*u ≤ (1-θ)*rankX D k →
      let xs := D.sequence.schedules k
      let B := Real.exp (c1*u)
      let Λ := counterPadding D.sequence k
      ∀ l r : ℝ,Real.log (Real.exp (α*u)-B) ≤ l → l ≤ r →
        r ≤ Real.log (Real.exp (β*u)-B) → ∀ η : ℝ,0 ≤ η → η ≤ δ →
        (∑ p ∈ (cartesianTree xs).delayedGoodVertices B Λ η l r ell,
          (cartesianTree xs).effectiveWeight B p) ≤ C*rankW D k := by
  obtain ⟨ell,δ,C0,hell,hδ,hC0,hfinite⟩ := delayed_band_finite
  obtain ⟨P,hP,u1,hu1,hpoint⟩ := pointwise_lemma D α β c1 θ hc1 hcα hαβ hθ hθ1
  obtain ⟨F,hF,u2,hu2,huniform⟩ := uniform_band_conditions D α β c1 θ hc1 hcα hαβ hθ hθ1
  let C := 2*C0*P
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨ell,δ,C,hell,hδ,hC,max u1 u2,hu1.trans (le_max_left _ _),?_⟩
  filter_upwards [hpoint,huniform] with k hp hs
  intro u hu hmargin
  have hu1' : u1 ≤ u := (le_max_left _ _).trans hu
  have hu2' : u2 ≤ u := (le_max_right _ _).trans hu
  have hup : 0<u := by linarith [hu1]
  have hpt := hp u hu1' hmargin
  have hscale := hs.2.2.2 u hu2' hmargin
  let xs := D.sequence.schedules k
  let T := cartesianTree xs
  let B := Real.exp (c1*u)
  let Λ := counterPadding D.sequence k
  let W := rankW D k
  have hT : T.Cartesian := cartesianTree_valid xs
  have hsched : T.schedule=xs := cartesianTree_schedule xs
  have hB : 2 ≤ B := hscale.1
  have hB0 : 0 ≤ B := by linarith
  have hΛ : 0 ≤ Λ := by linarith [D.padding_large k]
  have hBL : B<Real.exp (α*u) := Real.exp_lt_exp.mpr (by nlinarith)
  have hBH : B<Real.exp (β*u) := hBL.trans_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hαβ hup.le))
  have hLH : α*u ≤ β*u := mul_le_mul_of_nonneg_right hαβ hup.le
  have hfull : FullBandEstimates T.schedule.length (fun j => T.schedule[j.val]) (α*u) (β*u) B Λ W u P := by
    let Q := fun ys : List ℝ => FullBandEstimates ys.length (fun j => ys[j.val]) (α*u) (β*u) B Λ W u P
    change Q T.schedule
    rw [hsched]
    exact hpt.2.1
  have hrawstep : ∀ p ∈ T.vertexLogBand (α*u) (β*u),B<T.vertexValue p := by
    intro p hp'
    obtain ⟨hpv,hplog⟩ := Finset.mem_filter.mp hp'
    have hpos := (T.vertexValue_positive_iff hT p).mpr hpv
    exact hBL.trans_le ((Real.le_log_iff_exp_le hpos).mp hplog.1)
  have hraw := T.band_excess_budget hT (α*u) (β*u) B Λ W u P (by linarith) hΛ hrawstep hfull
  dsimp only
  intro l r hl hlr hr η hη hηδ
  have hsub : T.effectiveVertexBand B l r ⊆ T.vertexLogBand (α*u) (β*u) := by
    intro p hp'
    obtain ⟨hpv,hpB,hplog⟩ := Finset.mem_filter.mp hp'
    have hrawp := (effective_band_iff (T.vertexValue p) B (α*u) (β*u) hB0 hLH hBL).mp
      ⟨hpB,hl.trans hplog.1,hplog.2.trans hr⟩
    exact Finset.mem_filter.mpr ⟨hpv,hrawp.2⟩
  have hE : (∑ p ∈ T.effectiveVertexBand B l r,T.splitExcess p B Λ) ≤ P*W := by
    calc
      _ ≤ ∑ p ∈ T.vertexLogBand (α*u) (β*u),T.splitExcess p B Λ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp' hnot => T.splitExcess_nonneg p B Λ hB hΛ (hrawstep p hp'))
      _ ≤ _ := hraw
  have hcutpos : 0<B+Real.exp l := by linarith [Real.exp_pos l]
  have hloglow : Real.exp (α*u)-B ≤ Real.exp l := (Real.log_le_iff_le_exp (sub_pos.mpr hBL)).mp hl
  have hloghi : Real.exp l ≤ Real.exp (β*u)-B := (Real.le_log_iff_exp_le (sub_pos.mpr hBH)).mp (hlr.trans hr)
  let x := Real.log (B+Real.exp l)
  have hx : x ∈ Icc (α*u) (β*u) :=
    ⟨(Real.le_log_iff_exp_le hcutpos).mpr (by linarith),(Real.log_le_iff_le_exp hcutpos).mpr (by linarith)⟩
  have hex : Real.exp x=B+Real.exp l := Real.exp_log hcutpos
  have hprefix := strictRankCount_prefix xs.length (fun j => xs[j.val]) (B+Real.exp l)
  have hcut := hpt.1 x hx (strictRankCount xs.length (fun j => xs[j.val]) (B+Real.exp l)) (by rwa [hex])
  rw [hex] at hcut
  have hfront : (∑ p ∈ T.frontierPaths (B+Real.exp l),(T.paddedMass p B Λ)^nu) ≤ P*W := by
    rw [cartesian_frontier_power_eq xs (B+Real.exp l) B Λ hcutpos.le]
    exact hcut.2.2.1
  have hh := hfinite T B Λ η l r hT hB hΛ hη hηδ
  have hscaled := mul_le_mul_of_nonneg_left (add_le_add hE hfront) hC0.le
  change _ ≤ C*W
  dsimp only [C]
  nlinarith only [hh,hscaled]

end
end SilverAudit.Bands
