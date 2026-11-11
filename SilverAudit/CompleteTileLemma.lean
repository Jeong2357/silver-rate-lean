-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CompleteTileSmooth

namespace SilverAudit.Tiles
open Silver Bands SignedIntervals Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 6000000

/-- Full complete-tile lemma on actual counterexample bands: the original
chronological signed schedule, a convex 1-smooth function with minimum
zero, the source score/interface, and all retained original suffix
points, values and gradients under one isometric embedding. -/
theorem complete_tile (D : CounterexampleRanks) (ξ c1 θ a L : ℝ)
    (hξ : 0<ξ) (hc1 : 0<c1) (hc1small : c1<1/16) (hθ : 0<θ) (hθ1 : θ<1)
    (ha : 0<a) (ha2 : 2*a<1) :
    ∃ γ β C cstar : ℝ,0<γ ∧ γ<a/4 ∧ β<1 ∧ 0<C ∧ 0<cstar ∧
      ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ᶠ k in atTop,
        ∀ u : ℝ,u0 ≤ u → (1+3*ξ)*u ≤ (1-θ)*rankX D k →
        let T := cartesianTree (D.sequence.schedules k)
        let B := Real.exp (c1*u)
        let Λ := counterPadding D.sequence k
        let η := u^(-a)
        ∀ l r lo hi : ℝ,Real.log (Real.exp (u/4)-B) ≤ l → l ≤ r →
          r ≤ Real.log (Real.exp ((1+2*ξ)*u)-B) →
          Real.log (Real.exp (u/4)-B) ≤ lo → lo ≤ hi → hi ≤ Real.log (Real.exp ((1+2*ξ)*u)-B) →
          let Outer := T.jointGoodVertices (T.effectiveVertexBand B lo hi) B Λ η
          let S := T.jointGoodVertices (T.effectiveOpenBand B l r) B Λ η
          ∃ M : Finset (List Bool),M ⊆ S ∧ (∑ v ∈ M,T.effectiveWeight B v) ≤ C*rankW D k*u^β ∧
            (∀ v ∈ S\M,∀ z : List Bool,
              (∀ b : List Bool,b.length ≤ tileDepth u+2 → v++b ∈ Outer) →
              z ∈ Outer → z++[false] ∈ Outer → z++[true] ∈ Outer →
              ∀ y : ℝ,ImmediateFollowing T (B+Real.exp y) v z → |Real.log (T.vertexValue z-B)-y| ≤ L →
                SmoothCompleteResult T v z (followingExterior v) u Λ cstar) ∧
            (∑ v ∈ S\M,T.effectiveWeight B v*(drawdown (T.descend v).schedule/T.vertexValue (followingExterior v))) ≤ C*rankW D k := by
  obtain ⟨γ,β,C,cstar,hγ,hγa,hβ,hC,hcstar,u0,hu0,hband⟩ :=
    band_complete_construction D ξ c1 θ a L hξ hc1 hc1small hθ hθ1 ha ha2
  refine ⟨γ,β,C,cstar,hγ,hγa,hβ,hC,hcstar,u0,hu0,?_⟩
  filter_upwards [hband] with k hk
  intro u hu hmargin
  dsimp only
  intro l r lo hi hl hlr hr hlo hlohi hhi
  obtain ⟨M,hMsub,hMw,hcomplete,hdebt⟩ := hk u hu hmargin l r lo hi hl hlr hr hlo hlohi hhi
  refine ⟨M,hMsub,hMw,?_,hdebt⟩
  intro v hv z hselected hz hzL hzR y hnext hvis
  exact (hcomplete v hv z hselected hz hzL hzR y hnext hvis).smooth

end
end SilverAudit.Tiles
