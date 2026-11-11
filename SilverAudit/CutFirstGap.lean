-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CutRealCost

namespace SilverAudit.Capacity
noncomputable section
set_option maxHeartbeats 1200000

def MaskLE {n : ℕ} (s t : Fin n → Bool) : Prop := ∀ i, s i=true → t i=true
def MaskNonempty {n : ℕ} (s : Fin n → Bool) : Prop := ∃ i, s i=true
def MaskDisjoint {n : ℕ} (s t : Fin n → Bool) : Prop := ∀ i, ¬(s i=true ∧ t i=true)
def maskMeet {n : ℕ} (s t : Fin n → Bool) : Fin n → Bool := fun i => s i && t i
def maskJoin {n : ℕ} (s t : Fin n → Bool) : Fin n → Bool := fun i => s i || t i

theorem maskMeet_le_left {n : ℕ} (s t : Fin n → Bool) : MaskLE (maskMeet s t) s :=
  fun i hi => (Bool.and_eq_true_iff.mp hi).1

theorem maskMeet_le_right {n : ℕ} (s t : Fin n → Bool) : MaskLE (maskMeet s t) t :=
  fun i hi => (Bool.and_eq_true_iff.mp hi).2

theorem eligible_meet {n : ℕ} (h : Fin n → ℝ) (s t : Fin n → Bool) (hs : Eligible n h s) : Eligible n h (maskMeet s t) :=
  fun i hi => hs i ((Bool.and_eq_true_iff.mp hi).1)

theorem eligible_join {n : ℕ} (h : Fin n → ℝ) (s t : Fin n → Bool) (hs : Eligible n h s) (ht : Eligible n h t) :
    Eligible n h (maskJoin s t) := by
  intro i hi
  rcases Bool.or_eq_true_iff.mp hi with hi | hi
  · exact hs i hi
  · exact ht i hi

def firstGap : (n : ℕ) → (Fin n → ℝ) → (Fin n → Bool) → ℝ → ℝ
  | 0,_,_,Λ => Λ
  | n+1,h,mask,Λ => if mask 0 then 0 else h 0+firstGap n (fun i => h i.succ) (fun i => mask i.succ) Λ

theorem firstGap_nonnegative (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (Λ : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hΛ : 0 ≤ Λ) : 0 ≤ firstGap n h mask Λ := by
  induction n with
  | zero => exact hΛ
  | succ n ih =>
    rw [firstGap]
    split_ifs
    · rfl
    · exact add_nonneg (hh 0) (ih (fun i => h i.succ) (fun i => mask i.succ) (fun i => hh i.succ))

theorem firstGap_empty (n : ℕ) (h : Fin n → ℝ) (Λ : ℝ) :
    firstGap n h (fun _ => false) Λ=(List.ofFn h).sum+Λ := by
  induction n with
  | zero => simp [firstGap]
  | succ n ih => simp only [firstGap,Bool.false_eq_true,ite_false,ih,List.ofFn_succ,List.sum_cons]; ring

theorem firstGap_antitone (n : ℕ) (h : Fin n → ℝ) (s t : Fin n → Bool) (Λ : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hΛ : 0 ≤ Λ) (hst : MaskLE s t) : firstGap n h t Λ ≤ firstGap n h s Λ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [firstGap,firstGap]
    by_cases hs : s 0=true
    · rw [if_pos hs,if_pos (hst 0 hs)]
    · rw [if_neg hs]
      by_cases ht : t 0=true
      · rw [if_pos ht]
        exact add_nonneg (hh 0) (firstGap_nonnegative n _ _ Λ (fun i => hh i.succ) hΛ)
      · rw [if_neg ht]
        exact add_le_add le_rfl (ih (fun i => h i.succ) (fun i => s i.succ) (fun i => t i.succ)
          (fun i => hh i.succ) (fun i => hst i.succ))

/-- Only the first gap changes when its incoming accumulated mass changes. -/
theorem realCutCost_firstGap (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (acc Λ : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hacc : 0 ≤ acc) (hΛ : 0 ≤ Λ) (he : Eligible n h mask) :
    realCutCost n h mask acc Λ=
      (ArcCost.phi (acc+firstGap n h mask Λ)/ArcCost.phi (firstGap n h mask Λ))*realCutCost n h mask 0 Λ := by
  induction n generalizing acc with
  | zero =>
    simp only [realCutCost,firstGap,zero_add]
    have hp := (ArcCost.phi_positive Λ hΛ).ne'
    field_simp
  | succ n ih =>
    obtain ⟨h0,hs⟩ := (eligible_succ n h mask).mp he
    by_cases hm : mask 0=true
    · rw [firstGap,realCutCost,realCutCost,if_pos hm,if_pos hm,if_pos hm]
      simp only [zero_add,add_zero]
      have hp := (ArcCost.phi_positive 0 le_rfl).ne'
      field_simp <;> ring
    · rw [firstGap,realCutCost,realCutCost,if_neg hm,if_neg hm,if_neg hm]
      simp only [zero_add]
      rw [ih (fun i => h i.succ) (fun i => mask i.succ) (acc+h 0) (fun i => hh i.succ) (add_nonneg hacc (hh 0)) hs,
        ih (fun i => h i.succ) (fun i => mask i.succ) (h 0) (fun i => hh i.succ) (hh 0) hs]
      rw [← add_assoc acc (h 0)]
      have hp := (ArcCost.phi_positive (h 0+firstGap n (fun i => h i.succ) (fun i => mask i.succ) Λ)
        (add_nonneg (hh 0) (firstGap_nonnegative n _ _ Λ (fun i => hh i.succ) hΛ))).ne'
      field_simp <;> ring

/-- Every eligible nonempty cut ends its first gap strictly before the end
of the schedule. This is the strictness needed for disjoint cuts. -/
theorem firstGap_strict_empty (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (Λ : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hΛ : 0 ≤ Λ) (he : Eligible n h mask) (hn : MaskNonempty mask) :
    firstGap n h mask Λ < firstGap n h (fun _ => false) Λ := by
  induction n with
  | zero => obtain ⟨i,hi⟩ := hn; exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨h0,hs⟩ := (eligible_succ n h mask).mp he
    rw [firstGap,firstGap,if_neg Bool.false_ne_true]
    by_cases hm : mask 0=true
    · rw [if_pos hm]
      have hh0 := h0 hm
      have htail := firstGap_nonnegative n (fun i => h i.succ) (fun _ => false) Λ (fun i => hh i.succ) hΛ
      linarith
    · rw [if_neg hm]
      have hnTail : MaskNonempty (fun i : Fin n => mask i.succ) := by
        obtain ⟨i,hi⟩ := hn
        induction i using Fin.cases with
        | zero => exact False.elim (hm hi)
        | succ i => exact ⟨i,hi⟩
      exact add_lt_add_right (ih (fun i => h i.succ) (fun i => mask i.succ) (fun i => hh i.succ) hs hnTail) _

end
end SilverAudit.Capacity
