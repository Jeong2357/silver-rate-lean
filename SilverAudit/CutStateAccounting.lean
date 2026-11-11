-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.SelectedInsertion

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 1800000

def cutMasses (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (B Λ : ℝ) : List ℝ :=
  paddedGapMasses (cutGapLists n h mask []) B Λ

def cutPivots (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (B : ℝ) : List ℝ :=
  (selectedSteps n h mask).map (fun x => x-B)

def cutLog (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (B Λ : ℝ) : ℝ :=
  logCost (cutMasses n h mask B Λ) (cutPivots n h mask B)

def cutPotential (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (B Λ : ℝ) : ℝ :=
  massPotential (cutMasses n h mask B Λ)

theorem cutPivots_positive (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (B : ℝ)
    (hB : ∀ i, mask i=true → B < h i) : ∀ x ∈ cutPivots n h mask B, 0 < x := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  obtain ⟨i,hi,hiy⟩ := (selectedSteps_mem_iff n h mask y).mp hy
  have hh := hB i hi
  rw [hiy] at hh
  linarith

theorem cutMasses_positive (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (B Λ : ℝ)
    (hB : 0 < B) (hΛ : 0 ≤ Λ) : ∀ x ∈ cutMasses n h mask B Λ, 0 < x :=
  paddedGapMasses_positive _ B Λ hB hΛ

/-- The split accounting and nonnegative excess are instantiated for the
literal old and new cuts of the original signed schedule. -/
theorem actual_cut_insertion (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (j : Fin n)
    (hj : mask j=false) (B Λ : ℝ) (hB : 2 ≤ B) (hΛ : 0 ≤ Λ)
    (hselected : ∀ i, mask i=true → B < h i) (hpivot : B < h j) :
    ∃ (left right : List ℝ) (padding : ℝ), 0 ≤ padding ∧
      let a := prefixMax left+B
      let b := prefixMax right+B+padding
      let z := prefixMax (left++h j::right)+B+padding
      let t := h j-B
      cutLog n h mask B Λ-cutLog n h (Function.update mask j true) B Λ=Silver.gain a b t z ∧
      cutPotential n h mask B Λ-cutPotential n h (Function.update mask j true) B Λ=
        Silver.coefficient*t^Silver.nu*Silver.gain a b t z-Silver.excess a b t z ∧
      0 ≤ Silver.excess a b t z := by
  obtain ⟨left,right,padding,before,after,hpad,hOld,hNew⟩ := paddedCut_insertion n h mask j hj [] B Λ hΛ
  obtain ⟨ha,hb,ht,haz,hz,hdef⟩ := padded_split_masses left right (h j) B padding hB hpad hpivot
  have hOld' : cutMasses n h mask B Λ=before++(prefixMax (left++h j::right)+B+padding)::after := hOld
  have hNew' : cutMasses n h (Function.update mask j true) B Λ=
      before++(prefixMax left+B)::(prefixMax right+B+padding)::after := hNew
  have hbefore : ∀ x ∈ before, 0 < x := by
    intro x hx
    apply cutMasses_positive n h mask B Λ (by linarith) hΛ x
    rw [hOld']
    simp [hx]
  have hafter : ∀ x ∈ after, 0 < x := by
    intro x hx
    apply cutMasses_positive n h mask B Λ (by linarith) hΛ x
    rw [hOld']
    simp [hx]
  have hp := cutPivots_positive n h mask B hselected
  have hprod : (cutPivots n h (Function.update mask j true) B).prod=
      (cutPivots n h mask B++[h j-B]).prod := by
    unfold cutPivots
    rw [selectedSteps_prod_insert (fun x => x-B) n h mask j hj]
    simp only [List.prod_append,List.prod_singleton]
    ring
  have hlogNew : cutLog n h (Function.update mask j true) B Λ=
      logCost (cutMasses n h (Function.update mask j true) B Λ) (cutPivots n h mask B++[h j-B]) := by
    unfold cutLog logCost
    rw [hprod]
  refine ⟨left,right,padding,hpad,?_,?_,?_⟩
  · change logCost (cutMasses n h mask B Λ) (cutPivots n h mask B)-cutLog n h (Function.update mask j true) B Λ=_
    rw [hlogNew,hOld',hNew']
    exact split_log_accounting before after (cutPivots n h mask B) _ _ _ _ hbefore hafter hp ha hb ht (ha.trans_le haz)
  · change massPotential (cutMasses n h mask B Λ)-massPotential (cutMasses n h (Function.update mask j true) B Λ)=_
    rw [hOld',hNew',split_mass_accounting]
    unfold Silver.excess
    ring
  · obtain ⟨c,hc,hbound⟩ := padded_split
    have hlow := (hbound left right (h j) B padding hB hpad hpivot).2.2.2
    have hcost : 0 ≤ min 1 (drawdown left/(h j-B)) := le_min (by norm_num) (div_nonneg (drawdown_nonneg _) ht.le)
    exact (mul_nonneg (mul_nonneg hc.le (Real.rpow_nonneg ht.le _)) hcost).trans hlow

end
end SilverAudit.Bands
