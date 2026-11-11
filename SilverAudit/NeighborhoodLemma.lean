-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.BandNeighborhoods

namespace SilverAudit.Transport
open Bands Tiles Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 10000000

/-- Source Lemma neighborhoods on the actual dyadic bands. All endpoint,
integral, pruning and exceptional-set budgets are derived, and the original
positive total power drop is retained for the final contradiction. -/
theorem neighborhoods_lemma (D : CounterexampleRanks) (c1 a : ℝ)
    (hc1 : 0<c1) (hc1small : c1<1/16) (ha : 0<a) (ha2 : 2*a<1) :
    ∃ z A0 Cb L L0 β Ct cstar c0 κ0 κ1 ell C : ℝ,
      0<z ∧ z ≤ 1/4 ∧ 0<A0 ∧ 0<Cb ∧ 0<L ∧ 2*Real.log Silver.rho+2 ≤ L0 ∧
      β<1 ∧ 0<Ct ∧ 0<cstar ∧ 0<c0 ∧ 0<κ0 ∧ κ0<κ1 ∧ Real.log Silver.rho<ell ∧ 0<C ∧
      Tendsto (bandBottomScale D) atTop atTop ∧ ∀ᶠ k in atTop,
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
          let S := T.jointGoodVertices (T.effectiveOpenBand B l r) B Λ η
          let Outer := T.jointGoodVertices (T.effectiveVertexBand B lo hi) B Λ η
          ∃ M : Finset (List Bool),M ⊆ S ∧
            let A := admissibleTiles T Outer M u B Λ η L l r
            let Bad := transportExcluded T A B Λ η l r L0
            A ⊆ S ∧ (∑ v ∈ Bad,T.effectiveWeight B v) ≤ Ct*rankW D k*u^β ∧
              (∑ v ∈ A,T.effectiveWeight B v*max (completeScore T v (tileDepth u) Λ cstar) 0) ≤ Ct*rankW D k ∧
              NeighborhoodConclusion T A B Λ η l r L0 u (rankW D k) c0 κ0 κ1 ell C := by
  obtain ⟨z,hz,hz1,A0,Cb,hA0,hCb,hY,hBands⟩ := band_budgets D c1 hc1 hc1small
  let ξ := z/128
  let θ := z/4
  have hξ : 0<ξ := div_pos hz (by norm_num)
  have hθ : 0<θ := div_pos hz (by norm_num)
  have hθ1 : θ<1 := by dsimp only [θ]; linarith only [hz1]
  obtain ⟨L,L0,β,Ct,cstar,c0,κ0,κ1,ell,C,hL,hL0,hβ,hCt,hcstar,hc0,hκ0,hκ01,hell,hC,uN,huN,hN⟩ :=
    band_neighborhoods_from_endpoint D ξ c1 θ a Cb hξ hc1 hc1small hθ hθ1 ha ha2 hCb.le
  obtain ⟨hY',hU,hScales⟩ := counterexample_band_scales D z hz hz1
  let uAll := max uN (Real.log Silver.rho/(2*ξ))
  refine ⟨z,A0,Cb,L,L0,β,Ct,cstar,c0,κ0,κ1,ell,C,hz,hz1,hA0,hCb,hL,hL0,hβ,hCt,hcstar,hc0,hκ0,hκ01,hell,hC,hY,?_⟩
  filter_upwards [hBands,hN,hScales,hY.eventually_ge_atTop uAll] with k hB hk hS hYlarge
  dsimp only at hB ⊢
  let xs := D.sequence.schedules k
  let T := cartesianTree xs
  let U := bandTopScale D z k
  let Y := bandBottomScale D k
  obtain ⟨hYpos,hUpos,m,hm,hYm,hsmall,x,hloc,hoff,hdec,hBudget,hEndpoint,hInside,hPower⟩ := hB
  refine ⟨m,hm,x,hloc,hoff,hdec,hBudget,hPower,?_⟩
  intro i
  let u := dyadicScale U i.val
  let B := Real.exp (c1*u)
  let Λ := counterPadding D.sequence k
  let η := u^(-a)
  let xl := x i.succ
  let xr := x i.castSucc
  let l := Real.log (Real.exp xl-B)
  let r := Real.log (Real.exp xr-B)
  let lo := Real.log (Real.exp (u/4)-B)
  let hi := Real.log (Real.exp ((1+2*ξ)*u)-B)
  have huY : Y ≤ u := (hloc i.castSucc).1
  have huAll : uAll ≤ u := hYlarge.trans huY
  have huN : uN ≤ u := (le_max_left _ _).trans huAll
  have hu0 : 0<u := dyadicScale_positive U hUpos i.val
  have huTop : u ≤ U := by
    calc
      _ ≤ dyadicScale U 0 := dyadicScale_antitone U hUpos.le (Nat.zero_le i.val)
      _ = U := by simp only [dyadicScale,pow_zero,div_one]
  have hmargin : (1+3*ξ)*u ≤ (1-θ)*rankX D k :=
    (mul_le_mul_of_nonneg_left huTop (by dsimp only [ξ]; positivity)).trans hS.2.2
  have hxl : u/2 ≤ xl := by
    have hh := (hloc i.succ).2.1
    simpa only [Fin.val_succ,dyadicScale_succ] using hh
  have hxr : xr ≤ (1+ξ)*u := (hloc i.castSucc).2.2
  have hxorder : xl<xr := hdec i.castSucc i.succ (by simp only [Fin.lt_iff_val_lt_val,Fin.val_castSucc,Fin.val_succ]; omega)
  have hBL : B<Real.exp (u/4) := Real.exp_lt_exp.mpr (by nlinarith)
  have hBxl : B<Real.exp xl := hBL.trans_le (Real.exp_le_exp.mpr (by linarith only [hxl,hu0]))
  have hBxr : B<Real.exp xr := hBxl.trans (Real.exp_lt_exp.mpr hxorder)
  have hBH : B<Real.exp ((1+2*ξ)*u) := hBxr.trans_le (Real.exp_le_exp.mpr (by nlinarith only [hxr,hξ,hu0]))
  have hl : Real.log (Real.exp (u/4)-B) ≤ l :=
    Real.log_le_log (sub_pos.mpr hBL) (sub_le_sub_right (Real.exp_le_exp.mpr (by linarith only [hxl,hu0])) B)
  have hlr : l ≤ r := Real.log_le_log (sub_pos.mpr hBxl) (sub_le_sub_right (Real.exp_le_exp.mpr hxorder.le) B)
  have hr : r ≤ Real.log (Real.exp ((1+2*ξ)*u)-B) :=
    Real.log_le_log (sub_pos.mpr hBxr) (sub_le_sub_right (Real.exp_le_exp.mpr (by nlinarith only [hxr,hξ,hu0])) B)
  have hlohi : lo ≤ hi := Real.log_le_log (sub_pos.mpr hBL)
    (sub_le_sub_right (Real.exp_le_exp.mpr (by nlinarith only [hξ,hu0])) B)
  have huω : Real.log Silver.rho/(2*ξ) ≤ u := (le_max_right _ _).trans huAll
  have hω : Real.log Silver.rho/2 ≤ ξ*u := by
    have hh := (div_le_iff₀ (by positivity : 0<2*ξ)).mp huω
    nlinarith only [hh]
  have hexpand := effective_interval_expansion B xr ((1+2*ξ)*u) (Real.exp_nonneg _)
    (by nlinarith only [hxr,hξ,hu0]) hBxr
  have hWindow : r+Real.log Silver.rho/2 ≤ hi := by
    change (1+2*ξ)*u-xr ≤ hi-r at hexpand
    nlinarith only [hexpand,hxr,hω]
  exact hk u huN hmargin l r lo hi hl hlr hr le_rfl hlohi le_rfl hl hWindow (hEndpoint i)

end
end SilverAudit.Transport
