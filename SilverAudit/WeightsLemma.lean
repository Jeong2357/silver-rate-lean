-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.DyadicEffectiveBands

namespace SilverAudit.Transport
open Bands Tiles Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 11000000

/-- Source Lemma weights on the actual selected dyadic bands. The same
literal logistic mask satisfies every assertion, with one uniform small
epsilon parameter and the proved stretched-exponential remainder. -/
theorem weights_lemma (D : CounterexampleRanks) (c1 a : ℝ)
    (hc1 : 0<c1) (hc1small : c1<1/16) (ha : 0<a) (ha2 : 2*a<1) :
    ∃ z A0 Cb L L0 β Ct cstar c0 κ0 κ1 ell Cn Cw : ℝ,
      0<z ∧ z ≤ 1/4 ∧ 0<A0 ∧ 0<Cb ∧ 0<L ∧ 2*Real.log Silver.rho+2 ≤ L0 ∧
      β<1 ∧ 0<Ct ∧ 0<cstar ∧ 0<c0 ∧ 0<κ0 ∧ κ0<κ1 ∧ Real.log Silver.rho<ell ∧ 0<Cn ∧ 0<Cw ∧
      Tendsto (bandBottomScale D) atTop atTop ∧
      ∀ ε : ℝ,0<ε → ε ≤ 1/4 → ∃ c : ℝ,0<c ∧ ∀ᶠ k in atTop,
      let xs := D.sequence.schedules k
      let T := cartesianTree xs
      let U := bandTopScale D z k
      let Y := bandBottomScale D k
      let ξ := z/128
      ∃ m : ℕ,1 ≤ m ∧ ∃ x : Fin (m+1) → ℝ,
        (∀ i,Y ≤ dyadicScale U i.val ∧ x i ∈ Set.Icc (dyadicScale U i.val) ((1+ξ)*dyadicScale U i.val)) ∧
        (∀ i,∀ j : Fin xs.length,Real.exp (x i) ≠ xs[j.val]) ∧
        (∀ i j : Fin (m+1),i<j → x j<x i) ∧
        (∀ i : Fin m,BandBudgetAt xs (Real.exp (c1*dyadicScale U i.val))
          (counterPadding D.sequence k) (rankW D k) (dyadicScale U i.val) ξ Cb) ∧
        A0*rankW D k ≤ (∑ i : Fin m,∑ p ∈ T.vertexOpenBand (x i.succ) (x i.castSucc),
          T.splitDrop p (Real.exp (c1*dyadicScale U i.val)) (counterPadding D.sequence k)) ∧
        ∀ i : Fin m,
          let u := dyadicScale U i.val
          let B := Real.exp (c1*u)
          let Λ := counterPadding D.sequence k
          let η := u^(-a)
          let l := Real.log (Real.exp (x i.succ)-B)
          let r := Real.log (Real.exp (x i.castSucc)-B)
          let lo := Real.log (Real.exp (u/4)-B)
          let hi := Real.log (Real.exp ((1+2*ξ)*u)-B)
          let V := T.effectiveOpenBand B l r
          let S := T.jointGoodVertices V B Λ η
          let Outer := T.jointGoodVertices (T.effectiveVertexBand B lo hi) B Λ η
          ∃ M : Finset (List Bool),M ⊆ S ∧
            let A := admissibleTiles T Outer M u B Λ η L l r
            let Bad := transportExcluded T A B Λ η l r L0
            let s := ε/(ell*((tileDepth u:ℝ)+4))
            let H := logisticTransportMask T A B Λ η l r L0 u κ0 κ1 ell s
            A ⊆ S ∧ (∑ v ∈ Bad,T.effectiveWeight B v) ≤ Ct*rankW D k*u^β ∧
              (∑ v ∈ A,T.effectiveWeight B v*max (completeScore T v (tileDepth u) Λ cstar) 0) ≤ Ct*rankW D k ∧
              WeightsConclusion T A V B Λ η u (rankW D k) c0 a ε (stretchedRemainder c u) Cw H := by
  obtain ⟨z,A0,Cb,L,L0,β,Ct,cstar,c0,κ0,κ1,ell,Cn,hz,hz1,hA0,hCb,hL,hL0,hβ,hCt,hcstar,hc0,hκ0,hκ01,hell,hCn,hY,hN⟩ :=
    neighborhoods_lemma D c1 a hc1 hc1small ha ha2
  let ξ := z/128
  let θ := z/4
  have hξ : 0<ξ := div_pos hz (by norm_num)
  have hθ : 0<θ := div_pos hz (by norm_num)
  have hθ1 : θ<1 := by dsimp only [θ]; linarith only [hz1]
  obtain ⟨Cw,hCw,hWeights⟩ := band_weights_from_neighborhoods D ξ c1 θ a L0 c0 κ0 κ1 ell Cn
    hξ hc1 hc1small hθ hθ1 ha hL0 hc0 hκ0 hκ01 hell hCn
  obtain ⟨hY',hU,hScales⟩ := counterexample_band_scales D z hz hz1
  refine ⟨z,A0,Cb,L,L0,β,Ct,cstar,c0,κ0,κ1,ell,Cn,Cw,hz,hz1,hA0,hCb,hL,hL0,hβ,hCt,hcstar,hc0,hκ0,hκ01,hell,hCn,hCw,hY,?_⟩
  intro ε hε hε1
  obtain ⟨c,hc,u0,hu0,hw⟩ := hWeights ε hε hε1
  refine ⟨c,hc,?_⟩
  filter_upwards [hN,hw,hScales,hY.eventually_ge_atTop u0] with k hNk hwk hS hYlarge
  dsimp only at hNk ⊢
  let xs := D.sequence.schedules k
  let T := cartesianTree xs
  let U := bandTopScale D z k
  let Y := bandBottomScale D k
  obtain ⟨m,hm,x,hloc,hoff,hdec,hBudget,hPower,hBand⟩ := hNk
  refine ⟨m,hm,x,hloc,hoff,hdec,hBudget,hPower,?_⟩
  intro i
  let u := dyadicScale U i.val
  let B := Real.exp (c1*u)
  let Λ := counterPadding D.sequence k
  let η := u^(-a)
  let l := Real.log (Real.exp (x i.succ)-B)
  let r := Real.log (Real.exp (x i.castSucc)-B)
  let lo := Real.log (Real.exp (u/4)-B)
  let hi := Real.log (Real.exp ((1+2*ξ)*u)-B)
  let V := T.effectiveOpenBand B l r
  let S := T.jointGoodVertices V B Λ η
  let Outer := T.jointGoodVertices (T.effectiveVertexBand B lo hi) B Λ η
  have hUpos : 0<U := by linarith only [hS.1,hS.2.1]
  have huPos : 0<u := dyadicScale_positive U hUpos i.val
  have huLarge : u0 ≤ u := hYlarge.trans (hloc i.castSucc).1
  have huTop : u ≤ U := by
    calc
      _ ≤ dyadicScale U 0 := dyadicScale_antitone U hUpos.le (Nat.zero_le i.val)
      _ = U := by simp only [dyadicScale,pow_zero,div_one]
  have hmargin : (1+3*ξ)*u ≤ (1-θ)*rankX D k :=
    (mul_le_mul_of_nonneg_left huTop (by dsimp only [ξ]; positivity)).trans hS.2.2
  obtain ⟨hBL,hl,hlr,hr⟩ := dyadic_effective_band_bounds U ξ c1 m x i hξ hc1small huPos (fun j => (hloc j).2) hdec
  obtain ⟨M,hM,hAS,hTarget,hScore,hNC⟩ := hBand i
  let A := admissibleTiles T Outer M u B Λ η L l r
  have hA : ∀ v ∈ A,T.IsJointGood v B Λ η := fun v hv => (Finset.mem_filter.mp (hAS hv)).2
  have hConclusion := hwk u huLarge hmargin l r hl hlr hr A hA hNC
  exact ⟨M,hM,hAS,hTarget,hScore,hConclusion⟩

end
end SilverAudit.Transport
