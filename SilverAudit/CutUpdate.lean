-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ActiveVariation

namespace SilverAudit.Capacity
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1400000

theorem update_tail_zero (n : ℕ) (h : Fin (n+1) → ℝ) (q : ℝ) :
    (fun i : Fin n => Function.update h 0 q i.succ)=(fun i => h i.succ) := by
  funext i
  simp [Function.update_apply]

theorem update_head_succ (n : ℕ) (h : Fin (n+1) → ℝ) (i : Fin n) (q : ℝ) :
    Function.update h i.succ q 0=h 0 := by simp [Function.update_apply,(Fin.succ_ne_zero i).symm]

theorem update_tail_succ (n : ℕ) (h : Fin (n+1) → ℝ) (i : Fin n) (q : ℝ) :
    (fun j : Fin n => Function.update h i.succ q j.succ)=
      Function.update (fun j => h j.succ) i q := by
  funext j
  simp [Function.update_apply]

/-- Modifying a selected coordinate only changes its denominator factor. -/
theorem realCutCost_update_selected (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool)
    (i : Fin n) (q acc Λ : ℝ) (hi : mask i=true) (he : Eligible n h mask) :
    realCutCost n (Function.update h i q) mask acc Λ=
      realCutCost n h mask acc Λ*(h i-2)/(q-2) := by
  induction n generalizing acc with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨hE0,hEt⟩ := (eligible_succ n h mask).mp he
    induction i using Fin.cases with
    | zero =>
      have hden : h 0-2 ≠ 0 := ne_of_gt (sub_pos.mpr (hE0 hi))
      simp only [realCutCost,hi,Bool.true_eq,if_true,Function.update_self,update_tail_zero]
      field_simp <;> ring
    | succ j =>
      have hij : mask j.succ=true := hi
      rw [realCutCost,realCutCost,update_head_succ,update_tail_succ]
      split_ifs with hm
      · rw [ih (fun k => h k.succ) (fun k => mask k.succ) j 0 hij hEt]
        ring
      · rw [ih (fun k => h k.succ) (fun k => mask k.succ) j (acc+h 0) hij hEt]

theorem eligible_update (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool)
    (i : Fin n) (q : ℝ) (he : Eligible n h mask) (hq : 2 < q) :
    Eligible n (Function.update h i q) mask := by
  intro j hj
  by_cases hji : j=i
  · subst j
    simpa using hq
  · simpa [Function.update_apply,hji] using he j hj

theorem nonnegative_update (n : ℕ) (h : Fin n → ℝ) (i : Fin n) (q : ℝ)
    (hh : ∀ j, 0 ≤ h j) (hq : 0 ≤ q) : ∀ j, 0 ≤ Function.update h i q j := by
  intro j
  by_cases hji : j=i
  · subst j
    simpa using hq
  · simpa [Function.update_apply,hji] using hh j

/-- A small decrease of a selected step strictly raises its cut cost. -/
theorem cutCost_decrease_selected (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool)
    (i : Fin n) (acc Λ t : ℝ) (hh : ∀ j, 0 ≤ h j) (hacc : 0 ≤ acc) (hΛ : 0 ≤ Λ)
    (he : Eligible n h mask) (hi : mask i=true) (ht : 0 < t) (htop : t < h i-2) :
    cutCost n h mask acc Λ < cutCost n (Function.update h i (h i-t)) mask acc Λ := by
  have hq : 2 < h i-t := by linarith
  have he' := eligible_update n h mask i (h i-t) he hq
  have hh' := nonnegative_update n h i (h i-t) hh (by linarith)
  have hpos := realCutCost_positive n h mask acc Λ hh hacc hΛ he
  have hfactor : 1 < (h i-2)/(h i-t-2) := (lt_div_iff₀ (by linarith)).mpr (by linarith)
  rw [cutCost_eq_ofReal n h mask acc Λ hh hacc hΛ he,
    cutCost_eq_ofReal n (Function.update h i (h i-t)) mask acc Λ hh' hacc hΛ he',
    realCutCost_update_selected n h mask i (h i-t) acc Λ hi he]
  have hincr : realCutCost n h mask acc Λ < realCutCost n h mask acc Λ*(h i-2)/(h i-t-2) := by
    have hmul := mul_lt_mul_of_pos_left hfactor hpos
    simpa [mul_div_assoc] using hmul
  exact (ENNReal.ofReal_lt_ofReal_iff (hpos.trans hincr)).mpr hincr

end
end SilverAudit.Capacity
