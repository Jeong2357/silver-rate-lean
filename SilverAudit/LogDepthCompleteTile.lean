-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TileFallbackBoundary

namespace SilverAudit.Tiles
open Silver Bands SignedIntervals HighInterpolation Trajectory Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 6000000

/-- Literal actual-tree facts to be supplied by a selected counterexample
band and its immediately following visible shallow gap. -/
structure CompleteGeometry (T : ScheduleTree) (v r p : List Bool) (d : ℕ) (B Λ η L : ℝ) : Prop where
  nonterminal : v.all id=false
  selected_good : ∀ a : List Bool,a.length ≤ d+2 → T.IsGood (v++a) B Λ η
  selected_padding : ∀ a : List Bool,a.length ≤ d+2 → B/(T.vertexValue (v++a)-B) ≤ η
  following_left : ∃ j : ℕ,v=(p++[false])++List.replicate j true
  following_right : ∃ a : List Bool,r=(p++[true])++a
  exterior_good : T.IsJointGood p B Λ η
  fallback_good : T.IsGood r B Λ η
  fallback_left : T.IsGood (r++[false]) B Λ η
  fallback_right : T.IsGood (r++[true]) B Λ η
  exterior_terminal : terminalPathPadding p Λ=0
  fallback_terminal : terminalPathPadding r Λ=0
  exterior_padding : B/(T.vertexValue p-B) ≤ η
  fallback_padding : B/(T.vertexValue r-B) ≤ η
  fallback_left_padding : B/(T.vertexValue (r++[false])-B) ≤ η
  fallback_right_padding : B/(T.vertexValue (r++[true])-B) ≤ η
  logarithmic_visibility : Real.log (T.vertexValue v-B)-L ≤ Real.log (T.vertexValue r-B)

/-- Complete actual interpolation at the source's literal logarithmic
depth. Every high-lemma beta and signed negative-mass condition is
discharged from actual geometry and the exterior-target power bounds;
the constants and threshold precede every actual tree and suffix. -/
theorem log_depth_complete_construction : ∃ cstar > 0,∀ L C a γ : ℝ,
    0<C → 0 ≤ γ → 2*γ<a → ∃ δ u0 : ℝ,0<δ ∧ 1 ≤ u0 ∧
    ∀ (T : ScheduleTree) (v r p : List Bool) (u B Λ η : ℝ),
      u0 ≤ u → 2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ →
      CompleteGeometry T v r p (tileDepth u) B Λ η L →
      T.vertexValue p ≤ C*u^γ*T.vertexValue v →
      negativeMass (T.descend v).schedule ≤ C*u^(-a+γ)*T.intervalMass v →
      ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      ∀ (n : ℕ) (D : Data E n),D.x 0 ≠ 0 → SourceBounds D (tileSourceHeight T r) →
      let gs := completeGroups T v (tileDepth u) (T.vertexValue p)
      let allSteps := ((T.descend v).schedule++[T.vertexValue p])++List.ofFn D.steps
      ∃ R : Data (SpaceTower E gs.length) allSteps.length,
        List.ofFn R.steps=allSteps ∧ R.x 0 ≠ 0 ∧
        0<chainHeight T (tileSourceHeight T r) gs ∧ SourceBounds R (chainHeight T (tileSourceHeight T r) gs) ∧
        completeScore T v (tileDepth u) Λ cstar-8*drawdown (T.descend v).schedule/T.vertexValue p ≤
          Real.log ((‖D.x 0‖^2/‖R.x 0‖^2)*
            (ArcCost.phi (prefixMax (T.descend v).schedule)/(T.vertexValue p-2))^2) ∧
        R.d (Fin.last allSteps.length)+‖R.g (Fin.last allSteps.length)‖^2/2=
          D.d (Fin.last n)+‖D.g (Fin.last n)‖^2/2 ∧ PreservesSuffix R D := by
  obtain ⟨δc,ε,cneg,cstar,hδc,hδch,hε,hcneg,hcstar,hconstruct⟩ := complete_tile_construction
  refine ⟨cstar,hcstar,?_⟩
  intro L C a γ hC hγ hgap
  obtain ⟨t,δb,ht,htquarter,hδb,hδbeighth,hboundary⟩ := fallback_boundary_bounds ε L C hε hC
  obtain ⟨δi,hδi,hδih,hinputs⟩ := complete_chain_inputs ε t cneg hε ht hcneg
  let c := nearbySourceConstant L/C
  have hc : 0<c := div_pos (nearbySourceConstant_positive L) hC
  have hA : 0<rho⁻¹/2 := div_pos (inv_pos.mpr rho_positive) (by norm_num)
  have hA1 : rho⁻¹/2<1 := by
    have hq1 : rho⁻¹<1 := (inv_lt_one₀ rho_positive).mpr (by linarith [rho_bounds.1])
    linarith
  obtain ⟨uN,huN⟩ := eventually_atTop.mp (eventual_root_negative_budget (rho⁻¹/2) a γ C c cneg hA hA1 hγ hgap hc hcneg)
  let δ := min δc (min δb δi)
  let u0 := max 1 uN
  refine ⟨δ,u0,lt_min hδc (lt_min hδb hδi),le_max_left _ _,?_⟩
  intro T v r p u B Λ η hu hB hΛ hη hηδ geom htarget hnegative E _ _ _ n D hD hb
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have hu0 : 0<u := by linarith
  have huN' : uN ≤ u := (le_max_right _ _).trans hu
  have hηc := hηδ.trans (min_le_left _ _)
  have hηb := hηδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηi := hηδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hgoodV : T.IsGood v B Λ η := by simpa using geom.selected_good [] (by simp)
  have hpadV : B/(T.vertexValue v-B) ≤ η := by simpa using geom.selected_padding [] (by simp)
  obtain ⟨j,hleft⟩ := geom.following_left
  obtain ⟨b,hright⟩ := geom.following_right
  obtain ⟨hH,hhp,hdebt,hKe,hupper,hlower⟩ := hboundary T v r p j b B Λ η u γ hB hΛ hη hηb hu0
    hleft hright hgoodV geom.exterior_good geom.fallback_good geom.fallback_left geom.fallback_right
    geom.exterior_terminal geom.fallback_terminal hpadV geom.exterior_padding geom.fallback_padding
    geom.fallback_left_padding geom.fallback_right_padding geom.logarithmic_visibility htarget
  have hnegativeRatio : negativeMass (T.descend v).schedule/T.intervalMass v ≤ C*u^(-a+γ) :=
    (div_le_iff₀ (Shallow.intervalMass_positive T v)).mpr hnegative
  have hbudget := huN u huN' _ _ hlower hnegativeRatio
  have hi := hinputs T v (tileDepth u) (T.vertexValue p) (tileSourceHeight T r) B Λ η
    hB hΛ hη hηi geom.nonterminal hH geom.selected_good geom.selected_padding hKe hupper hbudget
  exact hconstruct T v (tileDepth u) (T.vertexValue p) (tileSourceHeight T r) B Λ η
    hB hΛ hη hηc geom.nonterminal hH hhp hdebt geom.selected_good hi E n D hD hb

end
end SilverAudit.Tiles
