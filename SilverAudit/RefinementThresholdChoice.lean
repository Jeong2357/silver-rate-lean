-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.EffectiveIntervalExpansion

namespace SilverAudit.Bands
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 3000000

/-- An actual band boundary with the required pointwise refinement budget,
chosen outside every original step threshold by the proved integral bound. -/
theorem refinement_threshold_choice (n : ℕ) (h : Fin n → ℝ) (B Λ u ξ W I : ℝ)
    (hB : 0 ≤ B) (hu : 0 < u) (hξ : 0 < ξ) (hBu : B < Real.exp u)
    (hW : 0 ≤ W) (hI : 0 ≤ I)
    (hbudget : (∫ y in Real.log (Real.exp u-B)..Real.log (Real.exp ((1+ξ)*u)-B),
      Real.exp (Silver.nu*y)*effectiveRefinementBudget n h B Λ y) ≤ I*W) :
    ∃ x ∈ Icc u ((1+ξ)*u),(∀ i : Fin n,Real.exp x ≠ h i) ∧
      let y := Real.log (Real.exp x-B)
      Real.exp (Silver.nu*y)*effectiveRefinementBudget n h B Λ y ≤ (I/ξ)*W/u := by
  classical
  let a := Real.log (Real.exp u-B)
  let b := Real.log (Real.exp ((1+ξ)*u)-B)
  let f : ℝ → ℝ := fun y => Real.exp (Silver.nu*y)*effectiveRefinementBudget n h B Λ y
  let critical : Finset ℝ := Finset.univ.image (fun i : Fin n => Real.log (h i-B))
  have hlen : ξ*u ≤ b-a := effective_band_selection_length B u ξ hB hu.le hξ.le hBu
  have hab : a<b := by have hh := mul_pos hξ hu; linarith
  have hf : IntervalIntegrable f volume a b :=
    weighted_thresholdState_integrable n h B a b (fun K => rankRefinementBudget n h K B Λ)
  obtain ⟨y,hy,hycrit,hymean⟩ := interval_mean_choice f a b (I*W) critical hab hf hbudget
  let x := Real.log (B+Real.exp y)
  have hex : Real.exp x=B+Real.exp y := Real.exp_log (by linarith [Real.exp_pos y])
  have hyeq : Real.log (Real.exp x-B)=y := by rw [hex,add_sub_cancel_left,Real.log_exp]
  have hx : x ∈ Icc u ((1+ξ)*u) := effective_threshold_in_band B u ((1+ξ)*u) y hB
    (by nlinarith) hBu ⟨hy.1.le,hy.2⟩
  have havoid : ∀ i : Fin n,Real.exp x ≠ h i := by
    intro i hi
    have hcrit : y ∈ critical := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by rw [← hi]; exact hyeq⟩
    exact hycrit hcrit
  have hratio : I*W/(b-a) ≤ I*W/(ξ*u) := div_le_div_of_nonneg_left (mul_nonneg hI hW) (mul_pos hξ hu) hlen
  have hid : I*W/(ξ*u)=(I/ξ)*W/u := by field_simp <;> ring
  refine ⟨x,hx,havoid,?_⟩
  dsimp only
  rw [hyeq]
  exact hymean.trans (hratio.trans_eq hid)

end
end SilverAudit.Bands
