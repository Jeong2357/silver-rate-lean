-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.BandGoodScaleData

namespace SilverAudit.Shallow
open Silver Bands Arc Glue SignedIntervals Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 5600000

/-- The full source shallow lemma on actual counterexample bands, for
every prescribed arc family and arbitrary nonzero positive-source suffix.
The compatible output data are realized by the actual finite-plane
Moreau envelope via Trajectory.Data.realization and finite interpolation. -/
theorem shallow_lemma (D : CounterexampleRanks) (ξ c1 θ a : ℝ)
    (hξ : 0<ξ) (hc1 : 0<c1) (hc1small : c1<1/16) (hθ : 0<θ) (hθ1 : θ<1) (ha : 0<a) :
    ∃ C u0 : ℝ,0<C ∧ 1 ≤ u0 ∧ ∀ᶠ k in atTop,
      ∀ u : ℝ,u0 ≤ u → (1+3*ξ)*u ≤ (1-θ)*rankX D k →
      let T := cartesianTree (D.sequence.schedules k)
      let B := Real.exp (c1*u)
      let Λ := counterPadding D.sequence k
      let η := u^(-a)
      ∀ l r : ℝ,Real.log (Real.exp (u/4)-B) ≤ l → l ≤ r → r ≤ Real.log (Real.exp ((1+2*ξ)*u)-B) →
        ∀ p : List Bool,
          p ∈ T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η →
          p++[false] ∈ T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η →
          p++[true] ∈ T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η → ¬T.Cancels p η →
          ∀ h : ℝ,2<h →
          ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
          ∀ (j n : ℕ) (rest : Fin j → ArcBlock) (Q : Trajectory.Data E n),Q.x 0 ≠ 0 →
            (∀ i,0 ≤ inner ℝ (Q.x 0) (Q.z i)) → (∀ i,0 ≤ inner ℝ (Q.x 0) (Q.g i)) →
            ∃ m : ℕ,∃ R : Trajectory.Data (Extended (Glue.Space (j+2) E)) m,
              List.ofFn R.steps=(T.descend p).schedule++[h]++blockPrefix rest (Fin.last j)++List.ofFn Q.steps ∧
              R.x 0 ≠ 0 ∧ Trajectory.SourceBounds R
                (T.intervalMass ((p++[false])++[false])+T.virtualPivot (p++[false])) ∧
              ((Q.d (Fin.last n)+‖Q.g (Fin.last n)‖^2/2)/‖Q.x 0‖^2)*(∏ i : Fin j,((rest i).b-1)/(rest i).D)^2*
                ((h-2)/ArcCost.phi (prefixMax (T.descend p).schedule))^2*
                Real.exp (-C/u-C*(|T.effectiveGain p Λ|+|T.effectiveGain (p++[false]) Λ|+|T.effectiveGain (p++[true]) Λ|)) ≤
                (R.d (Fin.last m)+‖R.g (Fin.last m)‖^2/2)/‖R.x 0‖^2 := by
  classical
  obtain ⟨C,δ,uc,hC,hδ,huc,hconstruct⟩ := shallow_uniform_construction
  obtain ⟨ub,hub,hbands⟩ := band_good_scale_data D ξ c1 θ a δ hξ hc1 hc1small hθ hθ1 ha hδ
  refine ⟨C,max uc ub,hC,huc.trans (le_max_left _ _),?_⟩
  filter_upwards [hbands] with k hk
  intro u hu hmargin
  have huc' : uc ≤ u := (le_max_left _ _).trans hu
  have hub' : ub ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0<u := by linarith [hub.trans hub']
  obtain ⟨hB,hηδ,hscales⟩ := hk u hub' hmargin
  let T := cartesianTree (D.sequence.schedules k)
  let B := Real.exp (c1*u)
  let Λ := counterPadding D.sequence k
  let η := u^(-a)
  have hT : T.Cartesian := cartesianTree_valid _
  have hΛ : 0 ≤ Λ := by linarith [D.padding_large k]
  have hη : 0 ≤ η := Real.rpow_nonneg hu0.le _
  dsimp only
  intro l r hl hlr hr p hp hL hR hcancel h hh E _ _ _ j n rest Q hQ hz hg
  have hpgood := (Finset.mem_filter.mp hp).2
  have hLgood := (Finset.mem_filter.mp hL).2
  have hRgood := (Finset.mem_filter.mp hR).2
  have hps := hscales l r hl hlr hr p hp
  have hLs := hscales l r hl hlr hr (p++[false]) hL
  have hRs := hscales l r hl hlr hr (p++[true]) hR
  obtain ⟨S,hSsteps,hSstart,hSpositive,hSvalues⟩ := Trajectory.normalize_positive_data Q hQ hz hg
  obtain ⟨m,R,hsteps,hne,hbounds,hcost⟩ := hconstruct E u huc' T p B Λ η h hT hB hΛ hη hηδ
    hpgood hLgood.1 hRgood.1 hps.2.1 hcancel hps.2.2.1 hLs.2.2.1 hRs.2.2.1 hRs.2.2.2 hh
    j n rest S hSstart (fun i => (hSpositive i).1) (fun i => (hSpositive i).2)
  rw [hSsteps] at hsteps
  rw [hSvalues (Fin.last n)] at hcost
  exact ⟨m,R,hsteps,hne,hbounds,hcost⟩

/-- Uniform interpretation of the source o(1) in H_fb=(sqrt(2)*q²+o(1))*M_r. -/
theorem shallow_height_asymptotic (D : CounterexampleRanks) (ξ c1 θ a ε : ℝ)
    (hξ : 0<ξ) (hc1 : 0<c1) (hc1small : c1<1/16) (hθ : 0<θ) (hθ1 : θ<1)
    (ha : 0<a) (hε : 0<ε) :
    ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ᶠ k in atTop,
      ∀ u : ℝ,u0 ≤ u → (1+3*ξ)*u ≤ (1-θ)*rankX D k →
      let T := cartesianTree (D.sequence.schedules k)
      let B := Real.exp (c1*u)
      let Λ := counterPadding D.sequence k
      let η := u^(-a)
      ∀ l r : ℝ,Real.log (Real.exp (u/4)-B) ≤ l → l ≤ r → r ≤ Real.log (Real.exp ((1+2*ξ)*u)-B) →
        ∀ p : List Bool,
          p ∈ T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η →
          p++[false] ∈ T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η →
          p++[true] ∈ T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η →
          |(T.intervalMass ((p++[false])++[false])+T.virtualPivot (p++[false]))/T.intervalMass p-
            Real.sqrt 2*rho⁻¹^2|<ε := by
  classical
  obtain ⟨δ,hδ,hheight⟩ := actual_fallback_height_ratio ε hε
  obtain ⟨u0,hu0,hbands⟩ := band_good_scale_data D ξ c1 θ a δ hξ hc1 hc1small hθ hθ1 ha hδ
  refine ⟨u0,hu0,?_⟩
  filter_upwards [hbands] with k hk
  intro u hu hmargin
  have hu0' : 0<u := by linarith
  obtain ⟨hB,hηδ,hscales⟩ := hk u hu hmargin
  dsimp only
  intro l r hl hlr hr p hp hL hR
  have hps := hscales l r hl hlr hr p hp
  have hLs := hscales l r hl hlr hr (p++[false]) hL
  have hRs := hscales l r hl hlr hr (p++[true]) hR
  exact hheight _ p _ _ _ hB (by linarith [D.padding_large k]) (Real.rpow_nonneg hu0'.le _) hηδ
    (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hL).2.1 (Finset.mem_filter.mp hR).2.1
    hps.2.1 hps.2.2.1 hLs.2.2.1 hRs.2.2.1

end
end SilverAudit.Shallow
