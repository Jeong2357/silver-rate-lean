-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.OpenBandPadError

namespace SilverAudit.Bands
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 4200000

def thresholdCountPower (xs : List ℝ) (x : ℝ) : ℝ :=
  (strictRankCount xs.length (fun j => xs[j.val]) (Real.exp x) : ℝ)*(Real.exp x)^Silver.nu

/-- Every allowed dyadic boundary family between the actual top and bottom
scales has total signed power decrease at least a fixed fraction of W.
This is uniform in the number of bands and in the later boundary choices. -/
theorem counterexample_band_power (D : CounterexampleRanks) (κ c c1 : ℝ)
    (hκ : 0<κ) (hc : 0<c) (hcsmall : c ≤ Silver.nu/8)
    (hc1 : 0<c1) (hc1small : c1<1/16)
    (hplateau : ∀ᶠ k in atTop,SmallPlateauAt D κ c k) :
    ∃ A : ℝ,0<A ∧ ∀ᶠ k in atTop,
      let xs := D.sequence.schedules k
      let U := bandTopScale D (c/Silver.nu) k
      let Y := bandBottomScale D k
      let ξ := (c/Silver.nu)/128
      ∀ m : ℕ,1 ≤ m → Y ≤ dyadicScale U m → dyadicScale U m<2*Y →
        ∀ x : Fin (m+1) → ℝ,
          (∀ i,x i ∈ Icc (dyadicScale U i.val) ((1+ξ)*dyadicScale U i.val)) →
          A*rankW D k ≤ ∑ i : Fin m,
            ∑ p ∈ (cartesianTree xs).vertexOpenBand (x i.succ) (x i.castSucc),
              (cartesianTree xs).splitDrop p (Real.exp (c1*dyadicScale U i.val)) (counterPadding D.sequence k) := by
  let z := c/Silver.nu
  let ξ := z/128
  let β := 1+3*ξ
  let η := z/4
  let a := Silver.nu*(1/2-c1)
  have hz : 0<z := div_pos hc Silver.nu_positive
  have hz1 : z ≤ 1/4 := (div_le_iff₀ Silver.nu_positive).mpr (by linarith)
  have hξ : 0<ξ := div_pos hz (by norm_num)
  have hξ1 : ξ<1 := by dsimp [ξ]; linarith
  have hη : 0<η := div_pos hz (by norm_num)
  have hη1 : η<1 := by dsimp [η]; linarith
  have ha : 0<a := mul_pos Silver.nu_positive (by linarith)
  obtain ⟨A,hA,hupper⟩ := counterexample_upper_cut_power D κ c c1 hκ hc hcsmall hc1 hc1small hplateau
  obtain ⟨C,hC,u0,hu0,hpoint⟩ := pointwise_lemma D (1/8) β c1 η hc1 (by linarith)
    (by dsimp [β]; linarith) hη hη1
  obtain ⟨hY,hU,hscales⟩ := counterexample_band_scales D z hz hz1
  refine ⟨A/2,div_pos hA (by norm_num),?_⟩
  filter_upwards [hupper,counterexample_bottom_cut_power D ξ hξ.le hξ1 (A/4) (by positivity),hpoint,hscales,
    hY.eventually_ge_atTop u0,(dyadicError_zero D a ha).eventually_lt_const (by positivity : 0<A/12),
    rankHeight_eventually_positive D] with k hup hbot hpt hs hy herr hh
  let xs := D.sequence.schedules k
  let U := bandTopScale D z k
  let Y := bandBottomScale D k
  let W := rankW D k
  let Λ := counterPadding D.sequence k
  let T := cartesianTree xs
  have hW : 0<W := mul_pos (by positivity) (Real.rpow_pos_of_pos hh _)
  have hYpos : 0<Y := hs.1
  have hUpos : 0<U := by linarith [hs.2.1]
  have hΛ : 0 ≤ Λ := by linarith [D.padding_large k]
  have hT : T.Cartesian := cartesianTree_valid xs
  have hsched : T.schedule=xs := cartesianTree_schedule xs
  dsimp only
  intro m hm hym hsmall x hx
  change ∀ i,x i ∈ Icc (dyadicScale U i.val) ((1+ξ)*dyadicScale U i.val) at hx
  have hscale : ∀ i : Fin (m+1),Y ≤ dyadicScale U i.val ∧ dyadicScale U i.val ≤ U := by
    intro i
    constructor
    · exact hym.trans (dyadicScale_antitone U hUpos.le (show i.val ≤ m by omega))
    · simpa only [dyadicScale,pow_zero,div_one] using
        dyadicScale_antitone U hUpos.le (Nat.zero_le i.val)
  have hloc : ∀ i : Fin m,dyadicScale U i.val/2 ≤ x i.succ ∧
      x i.succ ≤ x i.castSucc ∧ x i.succ ≤ β*dyadicScale U i.val := by
    intro i
    have hil := hx i.succ
    have hiu := hx i.castSucc
    change x i.succ ∈ Icc (dyadicScale U (i.val+1)) ((1+ξ)*dyadicScale U (i.val+1)) at hil
    change x i.castSucc ∈ Icc (dyadicScale U i.val) ((1+ξ)*dyadicScale U i.val) at hiu
    rw [dyadicScale_succ] at hil
    have hui := dyadicScale_positive U hUpos i.val
    dsimp only [β]
    exact ⟨hil.1,by nlinarith [hil.2,hiu.1],by nlinarith [hil.2]⟩
  have hcounts : ∀ i : Fin m,thresholdCountPower xs (x i.succ) ≤ W := by
    intro i
    have hsi := hscale i.castSucc
    change Y ≤ dyadicScale U i.val ∧ dyadicScale U i.val ≤ U at hsi
    have hui := dyadicScale_positive U hUpos i.val
    have hmargin : β*dyadicScale U i.val ≤ (1-η)*rankX D k :=
      (mul_le_mul_of_nonneg_left hsi.2 (by dsimp [β]; linarith)).trans hs.2.2
    have hxband : x i.succ ∈ Icc ((1/8)*dyadicScale U i.val) (β*dyadicScale U i.val) :=
      ⟨by nlinarith [(hloc i).1],(hloc i).2.2⟩
    exact ((hpt _ (hy.trans hsi.1) hmargin).1 _ hxband _ (strictRankCount_prefix _ _ _)).1
  have hBL : ∀ i : Fin m,Real.exp (c1*dyadicScale U i.val)<Real.exp (x i.succ) := by
    intro i
    apply Real.exp_lt_exp.mpr
    nlinarith [(hloc i).1,dyadicScale_positive U hUpos i.val]
  have hB : ∀ i : Fin m,1 ≤ Real.exp (c1*dyadicScale U i.val) := by
    intro i
    exact Real.one_le_exp_iff.mpr (mul_nonneg hc1.le (dyadicScale_positive U hUpos i.val).le)
  have hcountT : ∀ i : Fin m,
      (strictRankCount T.schedule.length (fun j => T.schedule[j.val]) (Real.exp (x i.succ)) : ℝ)*
        (Real.exp (x i.succ))^Silver.nu ≤ W := by
    intro i
    change thresholdCountPower T.schedule (x i.succ) ≤ W
    rw [hsched]
    exact hcounts i
  have hdrop := T.dyadic_power_decrease hT U Y c1 Λ W m x hUpos hYpos hym (by linarith) hΛ hW.le
    (fun i => (hloc i).2.1) hB hBL (fun i => (hloc i).1) hcountT
  rw [hsched] at hdrop
  have hx0 : x 0 ∈ Icc U ((1+ξ)*U) := by simpa only [Fin.val_zero,dyadicScale,pow_zero,div_one] using hx 0
  have hxm : x (Fin.last m) ∈ Icc Y (2*(1+ξ)*Y) := by
    have hl := hx (Fin.last m)
    change x (Fin.last m) ∈ Icc (dyadicScale U m) ((1+ξ)*dyadicScale U m) at hl
    exact ⟨hym.trans hl.1,by nlinarith [hl.2]⟩
  have hP0 : A*W ≤ thresholdPotential xs (x 0) 1 Λ := hup _ hx0
  have hPm : thresholdPotential xs (x (Fin.last m)) 1 Λ ≤ A/4*W := hbot _ hxm
  have herror : 3*W*(Real.exp (-(Silver.nu*(1/2-c1))*Y)/(1-Real.exp (-(Silver.nu*(1/2-c1))*Y))) ≤ A/4*W := by
    change 3*W*dyadicError D a k ≤ A/4*W
    nlinarith [mul_le_mul_of_nonneg_left herr.le hW.le]
  change A/2*W ≤ _
  linarith only [hP0,hPm,hdrop,herror]

end
end SilverAudit.Bands
