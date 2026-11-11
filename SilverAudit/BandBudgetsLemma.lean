-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.BandBudgetData

namespace SilverAudit.Bands
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 4200000

/-- The complete multiband proposition: actual off-step boundaries, all
signed and positive analytic budgets with one constant, vanishing minimum
scale, boundary refinement budgets, and positive total signed power drop. -/
theorem band_budgets (D : CounterexampleRanks) (c1 : ℝ) (hc1 : 0<c1) (hc1small : c1<1/16) :
    ∃ z : ℝ,0<z ∧ z ≤ 1/4 ∧ ∃ A C : ℝ,0<A ∧ 0<C ∧
      Tendsto (bandBottomScale D) atTop atTop ∧ ∀ᶠ k in atTop,
      let xs := D.sequence.schedules k
      let U := bandTopScale D z k
      let Y := bandBottomScale D k
      let ξ := z/128
      0<Y ∧ 0<U ∧ ∃ m : ℕ,1 ≤ m ∧ Y ≤ dyadicScale U m ∧ dyadicScale U m<2*Y ∧
        ∃ x : Fin (m+1) → ℝ,
          (∀ i,Y ≤ dyadicScale U i.val ∧ x i ∈ Icc (dyadicScale U i.val) ((1+ξ)*dyadicScale U i.val)) ∧
          (∀ i,∀ j : Fin xs.length,Real.exp (x i) ≠ xs[j.val]) ∧
          (∀ i j : Fin (m+1),i<j → x j<x i) ∧
          (∀ i : Fin m,BandBudgetAt xs (Real.exp (c1*dyadicScale U i.val))
            (counterPadding D.sequence k) (rankW D k) (dyadicScale U i.val) ξ C) ∧
          (∀ i : Fin m,let u := dyadicScale U i.val
            let y := Real.log (Real.exp (x i.castSucc)-Real.exp (c1*u))
            Real.exp (Silver.nu*y)*effectiveRefinementBudget xs.length (fun j => xs[j.val])
              (Real.exp (c1*u)) (counterPadding D.sequence k) y ≤ C*rankW D k/u) ∧
          (∀ i : Fin m,Icc (x i.succ) (x i.castSucc) ⊆
            Icc (dyadicScale U i.val/4) ((1+2*ξ)*dyadicScale U i.val)) ∧
          A*rankW D k ≤ ∑ i : Fin m,
            ∑ p ∈ (cartesianTree xs).vertexOpenBand (x i.succ) (x i.castSucc),
              (cartesianTree xs).splitDrop p (Real.exp (c1*dyadicScale U i.val)) (counterPadding D.sequence k) := by
  obtain ⟨κ,hκ,hκ1,c,hc,hcsmall,hplateau⟩ := small_rank_plateau_data D
  let z := c/Silver.nu
  let ξ := z/128
  let η := z/4
  have hz : 0<z := div_pos hc Silver.nu_positive
  have hz1 : z ≤ 1/4 := (div_le_iff₀ Silver.nu_positive).mpr (by linarith)
  have hξ : 0<ξ := div_pos hz (by norm_num)
  have hη : 0<η := div_pos hz (by norm_num)
  have hη1 : η<1 := by dsimp [η]; linarith
  obtain ⟨A,hA,hpower⟩ := counterexample_band_power D κ c c1 hκ hc hcsmall hc1 hc1small hplateau
  obtain ⟨P,hP,u0,hu0,hbudgets⟩ := uniform_band_budgets D ξ c1 η hξ hc1 hc1small hη hη1
  obtain ⟨R,hR,hY,hboundaries⟩ := counterexample_band_boundaries D z c1 hz hz1 hc1 hc1small
  obtain ⟨hY',hU,hscales⟩ := counterexample_band_scales D z hz hz1
  let C := P+R+1
  have hC : 0<C := by dsimp [C]; linarith
  have hPC : P ≤ C := by dsimp [C]; linarith
  have hRC : R ≤ C := by dsimp [C]; linarith
  refine ⟨z,hz,hz1,A,C,hA,hC,hY,?_⟩
  filter_upwards [hpower,hbudgets,hboundaries,hscales,hY.eventually_ge_atTop u0,rankHeight_eventually_positive D]
    with k hp hb hx hs hy hh
  let xs := D.sequence.schedules k
  let U := bandTopScale D z k
  let Y := bandBottomScale D k
  have hW : 0 ≤ rankW D k := (mul_pos (by positivity) (Real.rpow_pos_of_pos hh _)).le
  have hYpos : 0<Y := hs.1
  have hUpos : 0<U := by linarith [hs.2.1]
  obtain ⟨m,hm,hym,hsmall,x,hloc,hoff,hdec,href,hinside⟩ := hx
  have hscale : ∀ i : Fin (m+1),Y ≤ dyadicScale U i.val ∧ dyadicScale U i.val ≤ U := by
    intro i
    constructor
    · exact hym.trans (dyadicScale_antitone U hUpos.le (show i.val ≤ m by omega))
    · simpa only [dyadicScale,pow_zero,div_one] using dyadicScale_antitone U hUpos.le (Nat.zero_le i.val)
  refine ⟨hYpos,hUpos,m,hm,hym,hsmall,x,(fun i => ⟨(hscale i).1,hloc i⟩),hoff,hdec,?_,?_,hinside,?_⟩
  · intro i
    have hu := hscale i.castSucc
    change Y ≤ dyadicScale U i.val ∧ dyadicScale U i.val ≤ U at hu
    have hui := dyadicScale_positive U hUpos i.val
    have hmargin : (1+3*ξ)*dyadicScale U i.val ≤ (1-η)*rankX D k :=
      (mul_le_mul_of_nonneg_left hu.2 (by linarith)).trans hs.2.2
    exact (hb _ (hy.trans hu.1) hmargin).mono hPC hW hui
  · intro i
    have hr := href i.castSucc
    have hui := dyadicScale_positive U hUpos i.val
    have hbound := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hRC hW) hui.le
    exact hr.trans hbound
  · exact hp m hm hym hsmall x hloc

end
end SilverAudit.Bands
