-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.BandFinalFinite

namespace SilverAudit.Transport
open Bands Tiles Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 14000000

def bandFinalError (a c0 c u : ℝ) : ℝ :=
  1/(Real.log u)^3+u^(-c0)+stretchedRemainder c u+u^(-a)

/-- Source Proposition band-final on every actual selected dyadic band.
Epsilon is fixed after all uniform score constants, and all depth/tolerance
and weighted-gain hypotheses are discharged on the same actual masks. -/
theorem band_final_lemma (D : CounterexampleRanks) (c1 a : ℝ)
    (hc1 : 0<c1) (hc1small : c1<1/16) (ha : 0<a) (ha2 : 2*a<1) :
    ∃ z A0 C c0 c : ℝ,0<z ∧ z ≤ 1/4 ∧ 0<A0 ∧ 0<C ∧ 0<c0 ∧ 0<c ∧
      Tendsto (bandBottomScale D) atTop atTop ∧ ∀ᶠ k in atTop,
      let xs := D.sequence.schedules k
      let T := cartesianTree xs
      let U := bandTopScale D z k
      let Y := bandBottomScale D k
      let ξ := z/128
      ∃ m : ℕ,1 ≤ m ∧ ∃ x : Fin (m+1) → ℝ,
        (∀ i,Y ≤ dyadicScale U i.val ∧ x i ∈ Set.Icc (dyadicScale U i.val) ((1+ξ)*dyadicScale U i.val)) ∧
        (∀ i j : Fin (m+1),i<j → x j<x i) ∧
        A0*rankW D k ≤ (∑ i : Fin m,∑ v ∈ T.vertexOpenBand (x i.succ) (x i.castSucc),
          T.splitDrop v (Real.exp (c1*dyadicScale U i.val)) (counterPadding D.sequence k)) ∧
        ∀ i : Fin m,(∑ v ∈ T.vertexOpenBand (x i.succ) (x i.castSucc),
          T.splitDrop v (Real.exp (c1*dyadicScale U i.val)) (counterPadding D.sequence k)) ≤
            C*rankW D k*bandFinalError a c0 c (dyadicScale U i.val) := by
  obtain ⟨z,A0,Cb,L,L0,β,Ct,cstar,c0,κ0,κ1,ell,Cn,Cw,hz,hz1,hA0,hCb,hL,hL0,hβ,hCt,hcstar,hc0,hκ0,hκ01,hell,hCn,hCw,hY,hWeights⟩ :=
    weights_lemma D c1 a hc1 hc1small ha ha2
  obtain ⟨E,δ,hE,hδ,hfinite⟩ := finite_band_final
  let ξ := z/128
  let θ := z/4
  have hξ : 0<ξ := div_pos hz (by norm_num)
  have hθ : 0<θ := div_pos hz (by norm_num)
  have hθ1 : θ<1 := by dsimp only [θ]; linarith only [hz1]
  obtain ⟨G,δg,hG,hδg,ug,hug,hGains⟩ := effective_gains_lemma D ξ c1 θ hξ hc1 hc1small hθ hθ1
  let E0 := 2*Cw+E+1
  let B0 := E0*(cstar+24)
  have hE0 : 0<E0 := by dsimp only [E0]; positivity
  have hB0 : 0<B0 := mul_pos hE0 (by positivity)
  let ε := min (1/4:ℝ) (cstar/(4*B0))
  have hε : 0<ε := lt_min (by norm_num) (div_pos hcstar (by positivity))
  have hε1 : ε ≤ 1/4 := min_le_left _ _
  have hεB : B0*ε ≤ cstar/4 := by
    have hh := (le_div_iff₀ (by positivity : 0<4*B0)).mp (min_le_right (1/4:ℝ) (cstar/(4*B0)))
    nlinarith only [hh]
  obtain ⟨c,hc,hSelected⟩ := hWeights ε hε hε1
  let t0 := min (1/E) (cstar/(4*B0))
  have ht0 : 0<t0 := lt_min (by positivity) (by positivity)
  obtain ⟨ud,hud⟩ := eventually_atTop.mp ((tile_depth_tolerance_decay a ha).eventually_le_const ht0)
  obtain ⟨uη,huη⟩ := eventually_atTop.mp
    ((tendsto_rpow_neg_atTop ha).eventually_le_const (lt_min hδ hδg))
  let u0 := max ug (max ud (max uη (Real.exp 1)))
  let C1 := 16*Silver.coefficient*Ct
  let C2 := Silver.coefficient*E0*(1+16*cstar)*G+Cw
  let C := C1+C2+Cw+1
  have hC1 : 0<C1 := by dsimp only [C1]; have hh := Silver.coefficient_positive; positivity
  have hC2 : 0<C2 := by dsimp only [C2]; have hh := Silver.coefficient_positive; positivity
  have hC : 0<C := by dsimp only [C]; positivity
  have hCC1 : C1 ≤ C := by dsimp only [C]; linarith
  have hCC2 : C2 ≤ C := by dsimp only [C]; linarith
  have hCCw : Cw ≤ C := by dsimp only [C]; linarith
  refine ⟨z,A0,C,c0,c,hz,hz1,hA0,hC,hc0,hc,hY,?_⟩
  obtain ⟨hY',hU,hScales⟩ := counterexample_band_scales D z hz hz1
  filter_upwards [hSelected,hGains,hScales,hY.eventually_ge_atTop u0,rankHeight_eventually_positive D]
    with k hSel hgk hS hYlarge hheight
  dsimp only at hSel ⊢
  let xs := D.sequence.schedules k
  let T := cartesianTree xs
  let U := bandTopScale D z k
  let Y := bandBottomScale D k
  obtain ⟨m,hm,x,hloc,hoff,hdec,hBudgets,hPower,hBand⟩ := hSel
  refine ⟨m,hm,x,hloc,hdec,hPower,?_⟩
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
  have hW : 0 ≤ rankW D k := (mul_pos (by positivity) (Real.rpow_pos_of_pos hheight _)).le
  have hUpos : 0<U := by linarith only [hS.1,hS.2.1]
  have huPos : 0<u := dyadicScale_positive U hUpos i.val
  have huLarge : u0 ≤ u := hYlarge.trans (hloc i.castSucc).1
  have hlimits := huLarge
  dsimp only [u0] at hlimits
  simp only [max_le_iff] at hlimits
  obtain ⟨hug',hud',huη',huExp⟩ := hlimits
  have hlog : 1 ≤ Real.log u := (Real.le_log_iff_exp_le huPos).mpr huExp
  have huTop : u ≤ U := by
    calc
      _ ≤ dyadicScale U 0 := dyadicScale_antitone U hUpos.le (Nat.zero_le i.val)
      _ = U := by simp only [dyadicScale,pow_zero,div_one]
  have hmargin : (1+3*ξ)*u ≤ (1-θ)*rankX D k :=
    (mul_le_mul_of_nonneg_left huTop (by dsimp only [ξ]; positivity)).trans hS.2.2
  obtain ⟨hBL,hl,hlr,hr⟩ := dyadic_effective_band_bounds U ξ c1 m x i hξ hc1small huPos (fun j => (hloc j).2) hdec
  obtain ⟨M,hM,hAS,hTarget,hTile,hWeight⟩ := hBand i
  let A := admissibleTiles T Outer M u B Λ η L l r
  let slope := ε/(ell*((tileDepth u:ℝ)+4))
  let H := logisticTransportMask T A B Λ η l r L0 u κ0 κ1 ell slope
  let rem := stretchedRemainder c u
  have hB : 2 ≤ B := (hBudgets i).pad_large
  have hΛ : 0 ≤ Λ := by linarith [D.padding_large k]
  have hη : 0 ≤ η := Real.rpow_nonneg huPos.le _
  have hηδ : η ≤ δ := (huη u huη').trans (min_le_left _ _)
  have hηg : η ≤ δg := (huη u huη').trans (min_le_right _ _)
  have hdepth := hud u hud'
  have hsmall : E*((tileDepth u:ℝ)+2)*η ≤ 1 := by
    have hh := (le_div_iff₀ hE).mp (hdepth.trans (min_le_left _ _))
    nlinarith only [hh]
  have hdepthB : B0*((tileDepth u:ℝ)+2)*η ≤ cstar/4 := by
    have hh := (le_div_iff₀ (by positivity : 0<4*B0)).mp (hdepth.trans (min_le_right _ _))
    nlinarith only [hh]
  have hAbsorb : E0*(cstar+24)*(ε+((tileDepth u:ℝ)+2)*η) ≤ cstar := by
    change B0*(ε+((tileDepth u:ℝ)+2)*η) ≤ cstar
    nlinarith only [hεB,hdepthB,hcstar]
  have hGain0 := (hgk u hug' hmargin η hη hηg l r hl hlr hr).2.1
  have hSubset : S ⊆ T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η := by
    intro v hv
    obtain ⟨hvV,hgood⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hvV).1,hgood⟩
  have hGain : (∑ v ∈ S,T.effectiveWeight B v*|T.effectiveGain v Λ|) ≤ G*rankW D k :=
    (Finset.sum_le_sum_of_subset_of_nonneg hSubset
      (fun v hv hn => mul_nonneg (T.effectiveWeight_nonneg B v) (abs_nonneg _))).trans hGain0
  have hFinite := hfinite T A V B Λ η u (rankW D k) c0 a ε rem Cw cstar Ct G H
    hB hΛ hη hηδ hε.le (Real.exp_nonneg _) hCw.le hcstar.le hsmall hAbsorb hWeight hTile hGain
  have hInv := mul_le_mul_of_nonneg_left (scoreMass_inverse_log_bound u hlog)
    (mul_nonneg Silver.coefficient_positive.le hCt.le)
  rw [show (Silver.coefficient*Ct)*(1/scoreMass (tileDepth u))=Silver.coefficient*Ct/scoreMass (tileDepth u) by ring,
    show (Silver.coefficient*Ct)*(16/(Real.log u)^3)=C1*(1/(Real.log u)^3) by dsimp only [C1]; ring] at hInv
  have hError0 : 0 ≤ 1/(Real.log u)^3 := by positivity
  have hError1 : 0 ≤ u^(-c0)+u^(-a) := add_nonneg (Real.rpow_nonneg huPos.le _) (Real.rpow_nonneg huPos.le _)
  have hError2 : 0 ≤ rem := Real.exp_nonneg _
  have h1 := mul_le_mul_of_nonneg_right hCC1 hError0
  have h2 := mul_le_mul_of_nonneg_right hCC2 hError2
  have h3 := mul_le_mul_of_nonneg_right hCCw hError1
  have hCoeff : Silver.coefficient*Ct/scoreMass (tileDepth u)+C2*rem+Cw*(u^(-c0)+u^(-a)) ≤ C*bandFinalError a c0 c u := by
    dsimp only [bandFinalError]
    nlinarith only [hInv,h1,h2,h3]
  have hScaled := mul_le_mul_of_nonneg_right hCoeff hW
  have hUpper : (∑ v ∈ V,T.splitDrop v B Λ) ≤ C*rankW D k*bandFinalError a c0 c u := by
    nlinarith only [hFinite,hScaled]
  have hxorder : x i.succ<x i.castSucc := hdec i.castSucc i.succ (by
    simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ]; omega)
  have hRaw := effectiveOpenBand_raw_eq T (cartesianTree_valid _) B (x i.succ) (x i.castSucc) (Real.exp_nonneg _) hxorder.le hBL
  change (∑ v ∈ T.effectiveOpenBand B (Real.log (Real.exp (x i.succ)-B)) (Real.log (Real.exp (x i.castSucc)-B)),T.splitDrop v B Λ) ≤ _ at hUpper
  rw [hRaw] at hUpper
  exact hUpper

end
end SilverAudit.Transport
