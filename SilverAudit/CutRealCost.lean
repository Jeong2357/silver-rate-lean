-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CutEligibility

namespace SilverAudit.Capacity
noncomputable section
set_option maxHeartbeats 1200000

/-- The real gap-product cost on eligible cuts. -/
def realCutCost : (n : ℕ) → (Fin n → ℝ) → (Fin n → Bool) → ℝ → ℝ → ℝ
  | 0,_,_,acc,Λ => ArcCost.phi (acc+Λ)
  | n+1,h,mask,acc,Λ => if mask 0 then
      (ArcCost.phi acc/(h 0-2))*realCutCost n (fun i => h i.succ) (fun i => mask i.succ) 0 Λ
    else realCutCost n (fun i => h i.succ) (fun i => mask i.succ) (acc+h 0) Λ

theorem realCutCost_positive (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (acc Λ : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hacc : 0 ≤ acc) (hΛ : 0 ≤ Λ) (he : Eligible n h mask) :
    0 < realCutCost n h mask acc Λ := by
  induction n generalizing acc with
  | zero => exact ArcCost.phi_positive _ (add_nonneg hacc hΛ)
  | succ n ih =>
    obtain ⟨h0,hs⟩ := (eligible_succ n h mask).mp he
    rw [realCutCost]
    split_ifs with hm
    · exact mul_pos (div_pos (ArcCost.phi_positive _ hacc) (sub_pos.mpr (h0 hm)))
        (ih (fun i => h i.succ) (fun i => mask i.succ) 0 (fun i => hh i.succ) le_rfl hs)
    · exact ih (fun i => h i.succ) (fun i => mask i.succ) (acc+h 0) (fun i => hh i.succ) (add_nonneg hacc (hh 0)) hs

/-- Agreement with the original real checkpoint cost. The clamping used to
extend the cost continuously outside the nonnegative domain disappears here. -/
theorem cutCost_eq_ofReal (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (acc Λ : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hacc : 0 ≤ acc) (hΛ : 0 ≤ Λ) (he : Eligible n h mask) :
    cutCost n h mask acc Λ=ENNReal.ofReal (realCutCost n h mask acc Λ) := by
  induction n generalizing acc with
  | zero => exact congrArg ENNReal.ofReal (ArcCost.nonnegativePhi_eq _ (add_nonneg hacc hΛ))
  | succ n ih =>
    obtain ⟨h0,hs⟩ := (eligible_succ n h mask).mp he
    by_cases hm : mask 0=true
    · rw [cutCost,realCutCost,if_pos hm,if_pos hm,ArcCost.nonnegativePhi_eq acc hacc]
      have hden := sub_pos.mpr (h0 hm)
      rw [max_eq_left hden.le,ih (fun i => h i.succ) (fun i => mask i.succ) 0 (fun i => hh i.succ) le_rfl hs,
        ← ENNReal.ofReal_div_of_pos hden,
        ← ENNReal.ofReal_mul (div_nonneg (ArcCost.phi_positive _ hacc).le hden.le)]
    · rw [cutCost,realCutCost,if_neg hm,if_neg hm]
      exact ih (fun i => h i.succ) (fun i => mask i.succ) (acc+h 0) (fun i => hh i.succ) (add_nonneg hacc (hh 0)) hs

/-- The extended minimum equals the actual real cost of an eligible cut. -/
theorem cutValue_real_attained (n : ℕ) (h : Fin n → ℝ) (Λ : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hΛ : 0 ≤ Λ) :
    ∃ mask : Fin n → Bool, Eligible n h mask ∧
      cutValue n h Λ=ENNReal.ofReal (realCutCost n h mask 0 Λ) := by
  obtain ⟨mask,he,heq⟩ := cutValue_attained_eligible n h Λ
  exact ⟨mask,he,heq.symm.trans (cutCost_eq_ofReal n h mask 0 Λ hh le_rfl hΛ he)⟩

end
end SilverAudit.Capacity
