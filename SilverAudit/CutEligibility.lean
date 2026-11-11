-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CutContinuity

namespace SilverAudit.Capacity
noncomputable section
set_option maxHeartbeats 1000000

def Eligible (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) : Prop :=
  ∀ i, mask i=true → 2 < h i

theorem eligible_succ (n : ℕ) (h : Fin (n+1) → ℝ) (mask : Fin (n+1) → Bool) :
    Eligible (n+1) h mask ↔ (mask 0=true → 2 < h 0) ∧
      Eligible n (fun i => h i.succ) (fun i => mask i.succ) := by
  constructor
  · intro he
    exact ⟨he 0,fun i => he i.succ⟩
  · rintro ⟨h0,hs⟩ i
    induction i using Fin.cases with
    | zero => exact h0
    | succ i => exact hs i

/-- A selected step at or below 2 has infinite cost, and every valid finite
selection has finite cost. Thus the extended minimum is exactly the paper's
minimum over eligible cuts. -/
theorem cutCost_finite_iff (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (acc Λ : ℝ) :
    cutCost n h mask acc Λ ≠ ⊤ ↔ Eligible n h mask := by
  induction n generalizing acc with
  | zero =>
    constructor
    · intro _ i
      exact Fin.elim0 i
    · intro _
      exact ENNReal.ofReal_ne_top
  | succ n ih =>
    rw [eligible_succ,cutCost]
    by_cases hm : mask 0=true
    · rw [if_pos hm]
      have hnum : ENNReal.ofReal (ArcCost.nonnegativePhi acc) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (ArcCost.nonnegativePhi_positive acc)).ne'
      have hcoef : ENNReal.ofReal (ArcCost.nonnegativePhi acc)/ENNReal.ofReal (max (h 0-2) 0) ≠ 0 :=
        (ENNReal.div_pos hnum ENNReal.ofReal_ne_top).ne'
      have htail : cutCost n (fun i => h i.succ) (fun i => mask i.succ) 0 Λ ≠ 0 :=
        (cutCost_positive n _ _ 0 Λ).ne'
      constructor
      · intro hfinite
        have hh : 2 < h 0 := by
          by_contra hn
          have hmax : max (h 0-2) 0=0 := max_eq_right (by linarith)
          have he : ENNReal.ofReal (ArcCost.nonnegativePhi acc)/ENNReal.ofReal (max (h 0-2) 0)=⊤ := by
            rw [hmax,ENNReal.ofReal_zero,ENNReal.div_zero hnum]
          rw [he,ENNReal.top_mul htail] at hfinite
          exact hfinite rfl
        have htailFinite : cutCost n (fun i => h i.succ) (fun i => mask i.succ) 0 Λ ≠ ⊤ := by
          intro he
          rw [he,ENNReal.mul_top hcoef] at hfinite
          exact hfinite rfl
        exact ⟨fun _ => hh,(ih _ _ 0).mp htailFinite⟩
      · rintro ⟨hh,heTail⟩
        have hh0 := sub_pos.mpr (hh hm)
        have hden : ENNReal.ofReal (max (h 0-2) 0) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (lt_of_lt_of_le hh0 (le_max_left _ _))).ne'
        exact ENNReal.mul_ne_top (ENNReal.div_ne_top ENNReal.ofReal_ne_top hden) ((ih _ _ 0).mpr heTail)
    · rw [if_neg hm]
      simpa [hm] using ih (fun i => h i.succ) (fun i => mask i.succ) (acc+h 0)

theorem cutValue_attained_eligible (n : ℕ) (h : Fin n → ℝ) (Λ : ℝ) :
    ∃ mask : Fin n → Bool, Eligible n h mask ∧ cutCost n h mask 0 Λ=cutValue n h Λ := by
  obtain ⟨mask,he,hfinite⟩ := cutValue_attained n h Λ
  exact ⟨mask,(cutCost_finite_iff n h mask 0 Λ).mp hfinite,he⟩

end
end SilverAudit.Capacity
