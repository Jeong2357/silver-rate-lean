-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.PairChainLowerBound

namespace SilverAudit.Tiles
open Bands Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 5400000

/-- The local interface used by the finite pair assembly is supplied by
the already proved shallow construction on every actual eligible band. -/
theorem band_shallow_extension (D : CounterexampleRanks) (ξ c1 θ a : ℝ)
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
        p++[true] ∈ T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η →
        ¬T.Cancels p η → ∀ h : ℝ,2<h → ShallowExtension T p h u Λ C := by
  obtain ⟨C,u0,hC,hu0,hbuild⟩ := Shallow.shallow_lemma D ξ c1 θ a hξ hc1 hc1small hθ hθ1 ha
  refine ⟨C,u0,hC,hu0,?_⟩
  filter_upwards [hbuild] with k hk
  intro u hu hmargin
  dsimp only
  intro l r hl hlr hr p hp hL hR hn h hh
  have hlocal := hk u hu hmargin l r hl hlr hr p hp hL hR hn h hh
  intro E _ _ _ j n rest Q hQ hz hg
  obtain ⟨m,R,hsteps,hR,hbounds,hcost⟩ := hlocal E j n rest Q hQ hz hg
  refine ⟨m,R,hsteps,hR,?_,?_⟩
  · change Trajectory.SourceBounds R ((cartesianTree (D.sequence.schedules k)).intervalMass (p++[false,false])+
      (cartesianTree (D.sequence.schedules k)).virtualPivot (p++[false]))
    simpa only [List.append_assoc,List.singleton_append] using hbounds
  · simpa only [fallbackPenalty,neg_add,neg_div,sub_eq_add_neg] using hcost

end
end SilverAudit.Tiles
