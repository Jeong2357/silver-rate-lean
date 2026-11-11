-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CollarIntegratedBounds

namespace SilverAudit.Transport
open Bands Tiles Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 7500000

/-- Actual counterexample bands supply the complete tile set and the
small transport target family simultaneously. No exceptional-set budget
is an assumption of this theorem. -/
theorem transport_band_selection (D : CounterexampleRanks) (ξ c1 θ a : ℝ)
    (hξ : 0<ξ) (hc1 : 0<c1) (hc1small : c1<1/16) (hθ : 0<θ) (hθ1 : θ<1)
    (ha : 0<a) (ha2 : 2*a<1) :
    ∃ L ell β C cstar : ℝ,0<L ∧ 2*Real.log Silver.rho+2 ≤ ell ∧ β<1 ∧ 0<C ∧ 0<cstar ∧
      ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ᶠ k in atTop,
      ∀ u : ℝ,u0 ≤ u → (1+3*ξ)*u ≤ (1-θ)*rankX D k →
      let T := cartesianTree (D.sequence.schedules k)
      let B := Real.exp (c1*u)
      let Λ := counterPadding D.sequence k
      let η := u^(-a)
      ∀ l r lo hi : ℝ,Real.log (Real.exp (u/4)-B) ≤ l → l ≤ r →
        r ≤ Real.log (Real.exp ((1+2*ξ)*u)-B) →
        Real.log (Real.exp (u/4)-B) ≤ lo → lo ≤ hi → hi ≤ Real.log (Real.exp ((1+2*ξ)*u)-B) →
        lo ≤ l → r+Real.log Silver.rho/2 ≤ hi →
      let V := T.effectiveOpenBand B l r
      let S := T.jointGoodVertices V B Λ η
      let Outer := T.jointGoodVertices (T.effectiveVertexBand B lo hi) B Λ η
      ∃ M : Finset (List Bool),M ⊆ S ∧
        let A := admissibleTiles T Outer M u B Λ η L l r
        let Bad := transportExcluded T A B Λ η l r ell
        A ⊆ S ∧ (∑ v ∈ Bad,T.effectiveWeight B v) ≤ C*rankW D k*u^β ∧
          (∑ v ∈ A,T.effectiveWeight B v*max (completeScore T v (tileDepth u) Λ cstar) 0) ≤ C*rankW D k := by
  obtain ⟨L,βt,Ct,cstar,hL,hβt,hCt,hcstar,ut,hut,ht⟩ :=
    tile_budget_lemma D ξ c1 θ a hξ hc1 hc1small hθ hθ1 ha ha2
  obtain ⟨ell,β,Cb,hell,hβ,hCb,ub,hub,hb⟩ :=
    transport_target_weight_lemma D ξ c1 θ a βt Ct hξ hc1 hc1small hθ hθ1 ha ha2 hβt hCt.le
  let C := Ct+Cb+1
  have hC : 0<C := by dsimp only [C]; positivity
  refine ⟨L,ell,β,C,cstar,hL,hell,hβ,hC,hcstar,max ut ub,hut.trans (le_max_left _ _),?_⟩
  filter_upwards [ht,hb,rankHeight_eventually_positive D] with k htk hbk hh
  intro u hu hmargin
  have hut' : ut ≤ u := (le_max_left _ _).trans hu
  have hub' : ub ≤ u := (le_max_right _ _).trans hu
  have hu1 : 1 ≤ u := hut.trans hut'
  have hW : 0 ≤ rankW D k := (mul_pos (by positivity) (Real.rpow_pos_of_pos hh _)).le
  dsimp only
  intro l r lo hi hl hlr hr hlo hlohi hhi hlol hrhi
  obtain ⟨M,hM,hMw,hComplement,hScore⟩ := htk u hut' hmargin l r lo hi hl hlr hr hlo hlohi hhi hlol hrhi
  let T := cartesianTree (D.sequence.schedules k)
  let B := Real.exp (c1*u)
  let Λ := counterPadding D.sequence k
  let η := u^(-a)
  let Outer := T.jointGoodVertices (T.effectiveVertexBand B lo hi) B Λ η
  let A := admissibleTiles T Outer M u B Λ η L l r
  have hTarget := hbk u hub' hmargin l r hl hlr hr A hComplement
  have hBound : A ⊆ T.jointGoodVertices (T.effectiveOpenBand B l r) B Λ η :=
    (admissibleTiles_base T Outer M u B Λ η L l r).trans Finset.sdiff_subset
  refine ⟨M,hM,hBound,?_,?_⟩
  · have hs := mul_le_mul_of_nonneg_right (show Cb ≤ C by dsimp only [C]; linarith)
      (mul_nonneg hW (Real.rpow_nonneg (by linarith : 0 ≤ u) β))
    nlinarith only [hTarget,hs]
  · exact hScore.trans (mul_le_mul_of_nonneg_right (show Ct ≤ C by dsimp only [C]; linarith) hW)

end
end SilverAudit.Transport
