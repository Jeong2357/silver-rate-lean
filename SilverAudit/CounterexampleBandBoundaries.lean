-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CounterexampleBandScales

namespace SilverAudit.Bands
open Capacity SignedIntervals Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 3400000

/-- Actual dyadic band boundaries along the counterexample sequence. Their
minimum scale escapes to infinity, and every boundary avoids every input step. -/
theorem counterexample_band_boundaries (D : CounterexampleRanks) (z c1 : ℝ)
    (hz : 0 < z) (hz1 : z ≤ 1/4) (hc1 : 0 < c1) (hc1small : c1 < 1/16) :
    ∃ C : ℝ,0 < C ∧ Tendsto (bandBottomScale D) atTop atTop ∧ ∀ᶠ k in atTop,
      let xs := D.sequence.schedules k
      let U := bandTopScale D z k
      let Y := bandBottomScale D k
      let ξ := z/128
      ∃ m : ℕ,1 ≤ m ∧ Y ≤ dyadicScale U m ∧ dyadicScale U m<2*Y ∧
        ∃ x : Fin (m+1) → ℝ,
          (∀ i,x i ∈ Icc (dyadicScale U i.val) ((1+ξ)*dyadicScale U i.val)) ∧
          (∀ i,∀ j : Fin xs.length,Real.exp (x i) ≠ xs[j.val]) ∧
          (∀ i j : Fin (m+1),i<j → x j<x i) ∧
          (∀ i,let u := dyadicScale U i.val
            let y := Real.log (Real.exp (x i)-Real.exp (c1*u))
            Real.exp (Silver.nu*y)*effectiveRefinementBudget xs.length (fun j => xs[j.val])
              (Real.exp (c1*u)) (counterPadding D.sequence k) y ≤ C*rankW D k/u) ∧
          (∀ i : Fin m,Icc (x i.succ) (x i.castSucc) ⊆
            Icc (dyadicScale U i.val/4) ((1+2*ξ)*dyadicScale U i.val)) := by
  let ξ := z/128
  let β := 1+3*ξ
  let θ := z/4
  have hξ : 0 < ξ := div_pos hz (by norm_num)
  have hξ1 : ξ < 1 := by dsimp [ξ]; linarith
  have hθ : 0 < θ := div_pos hz (by norm_num)
  have hθ1 : θ < 1 := by dsimp [θ]; linarith
  have hc1α : c1 < (1/8:ℝ) := by linarith
  have hαβ : (1/8:ℝ) ≤ β := by dsimp [β]; linarith
  obtain ⟨I,hI,u0,hu0,hrefine⟩ := refinement_lemma D (1/8) β c1 θ hc1 hc1α hαβ hθ hθ1
  let C := I/ξ
  have hC : 0 < C := div_pos hI hξ
  obtain ⟨hY,hU,hscales⟩ := counterexample_band_scales D z hz hz1
  refine ⟨C,hC,hY,?_⟩
  filter_upwards [hrefine,hscales,hY.eventually_ge_atTop u0,rankHeight_eventually_positive D] with k hr hs hy hh
  obtain ⟨hYpos,hYU,hmargin⟩ := hs
  let xs := D.sequence.schedules k
  let U := bandTopScale D z k
  let Y := bandBottomScale D k
  have hW : 0 < rankW D k := mul_pos (by positivity) (Real.rpow_pos_of_pos hh _)
  have hbudget : ∀ u ∈ Icc Y U,
      (∫ y in Real.log (Real.exp u-Real.exp (c1*u))..Real.log (Real.exp ((1+ξ)*u)-Real.exp (c1*u)),
        Real.exp (Silver.nu*y)*effectiveRefinementBudget xs.length (fun j => xs[j.val])
          (Real.exp (c1*u)) (counterPadding D.sequence k) y) ≤ I*rankW D k := by
    intro u hu
    have huu : u0 ≤ u := hy.trans hu.1
    have hup : 0 < u := hYpos.trans_le hu.1
    have hβ : 0 ≤ β := by dsimp [β]; linarith
    have hmu : β*u ≤ (1-θ)*rankX D k := (mul_le_mul_of_nonneg_left hu.2 hβ).trans hmargin
    have hi := (hr u huu hmu).2
    let B := Real.exp (c1*u)
    have hBα : B < Real.exp ((1/8)*u) := Real.exp_lt_exp.mpr (by nlinarith)
    have hBu : B < Real.exp u := Real.exp_lt_exp.mpr (by nlinarith)
    have hBξ : B < Real.exp ((1+ξ)*u) := Real.exp_lt_exp.mpr (by nlinarith)
    have hlo : Real.log (Real.exp ((1/8)*u)-B) ≤ Real.log (Real.exp u-B) :=
      Real.log_le_log (sub_pos.mpr hBα) (sub_le_sub_right (Real.exp_le_exp.mpr (by nlinarith)) B)
    have hlh : Real.log (Real.exp u-B) ≤ Real.log (Real.exp ((1+ξ)*u)-B) :=
      Real.log_le_log (sub_pos.mpr hBu) (sub_le_sub_right (Real.exp_le_exp.mpr (by nlinarith)) B)
    have hhi : Real.log (Real.exp ((1+ξ)*u)-B) ≤ Real.log (Real.exp (β*u)-B) :=
      Real.log_le_log (sub_pos.mpr hBξ) (sub_le_sub_right (Real.exp_le_exp.mpr (by dsimp [β]; nlinarith)) B)
    exact hi _ _ hlo hlh hhi
  exact dyadic_boundary_choice xs.length (fun j => xs[j.val]) U Y ξ c1 (counterPadding D.sequence k) (rankW D k) I
    hYpos hYU hξ hξ1 (by linarith) hW.le hI.le hbudget

end
end SilverAudit.Bands
