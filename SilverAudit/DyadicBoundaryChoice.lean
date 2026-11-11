-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RefinementThresholdChoice

namespace SilverAudit.Bands
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 3200000

/-- A finite family of actual dyadic boundaries selected from the proved
refinement integrals, with all chronological step thresholds avoided. -/
theorem dyadic_boundary_choice (n : ℕ) (h : Fin n → ℝ) (U Y ξ c1 Λ W I : ℝ)
    (hY : 0 < Y) (hUY : 2*Y ≤ U) (hξ : 0 < ξ) (hξ1 : ξ < 1) (hc1 : c1 < 1)
    (hW : 0 ≤ W) (hI : 0 ≤ I)
    (hbudget : ∀ u ∈ Icc Y U,
      (∫ y in Real.log (Real.exp u-Real.exp (c1*u))..Real.log (Real.exp ((1+ξ)*u)-Real.exp (c1*u)),
        Real.exp (Silver.nu*y)*effectiveRefinementBudget n h (Real.exp (c1*u)) Λ y) ≤ I*W) :
    ∃ m : ℕ,1 ≤ m ∧ Y ≤ dyadicScale U m ∧ dyadicScale U m<2*Y ∧
      ∃ x : Fin (m+1) → ℝ,
        (∀ i,x i ∈ Icc (dyadicScale U i.val) ((1+ξ)*dyadicScale U i.val)) ∧
        (∀ i,∀ j : Fin n,Real.exp (x i) ≠ h j) ∧
        (∀ i j : Fin (m+1),i<j → x j<x i) ∧
        (∀ i,let u := dyadicScale U i.val
          let y := Real.log (Real.exp (x i)-Real.exp (c1*u))
          Real.exp (Silver.nu*y)*effectiveRefinementBudget n h (Real.exp (c1*u)) Λ y ≤ (I/ξ)*W/u) ∧
        (∀ i : Fin m,Icc (x i.succ) (x i.castSucc) ⊆
          Icc (dyadicScale U i.val/4) ((1+2*ξ)*dyadicScale U i.val)) := by
  classical
  obtain ⟨m,hm,hlast,hsmall,hscales,hstrict⟩ := dyadic_band_scales U Y hY hUY
  have hU : 0 < U := lt_of_lt_of_le (by positivity : 0 < 2*Y) hUY
  have hchoose : ∀ i : Fin (m+1),∃ x ∈ Icc (dyadicScale U i.val) ((1+ξ)*dyadicScale U i.val),
      (∀ j : Fin n,Real.exp x ≠ h j) ∧
      let y := Real.log (Real.exp x-Real.exp (c1*dyadicScale U i.val))
      Real.exp (Silver.nu*y)*effectiveRefinementBudget n h (Real.exp (c1*dyadicScale U i.val)) Λ y ≤
        (I/ξ)*W/dyadicScale U i.val := by
    intro i
    have hi : i.val ≤ m := by omega
    have hu : 0 < dyadicScale U i.val := hY.trans_le (hscales i.val hi)
    have hub : dyadicScale U i.val ≤ U := by
      have hh := dyadicScale_antitone U hU.le (Nat.zero_le i.val)
      simpa only [dyadicScale,pow_zero,div_one] using hh
    apply refinement_threshold_choice n h (Real.exp (c1*dyadicScale U i.val)) Λ (dyadicScale U i.val) ξ W I
      (Real.exp_nonneg _) hu hξ (Real.exp_lt_exp.mpr (by nlinarith)) hW hI
    exact hbudget _ ⟨hscales i.val hi,hub⟩
  choose x hx havoid hbound using hchoose
  have hdecreasing : ∀ i j : Fin (m+1),i<j → x j<x i := by
    intro i j hij
    have hidx : i.val+1 ≤ j.val := by exact hij
    have hscale : dyadicScale U j.val ≤ dyadicScale U i.val/2 := by
      rw [← dyadicScale_succ]
      exact dyadicScale_antitone U hU.le hidx
    have hmul := mul_le_mul_of_nonneg_left hscale (by linarith : 0 ≤ 1+ξ)
    have hp := dyadicScale_positive U hU i.val
    nlinarith [(hx i).1,(hx j).2]
  refine ⟨m,hm,hlast,hsmall,x,hx,havoid,hdecreasing,hbound,?_⟩
  intro i z hz
  have hi := (hx i.castSucc).2
  change x i.castSucc ≤ (1+ξ)*dyadicScale U i.val at hi
  have hj := (hx i.succ).1
  change dyadicScale U (i.val+1) ≤ x i.succ at hj
  rw [dyadicScale_succ] at hj
  have hp := dyadicScale_positive U hU i.val
  constructor
  · nlinarith [hz.1]
  · nlinarith [hz.2]

end
end SilverAudit.Bands
