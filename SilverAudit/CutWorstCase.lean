-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.MarkedSchedule

namespace SilverAudit.Capacity
noncomputable section
set_option maxHeartbeats 1600000

theorem eligible_positive_part (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) :
    Eligible n (fun i => max (h i) 0) mask ↔ Eligible n h mask := by
  constructor
  · intro he i hi
    have hp := he i hi
    rcases (lt_max_iff.mp hp) with hpos | hzero
    · exact hpos
    · linarith
  · intro he i hi
    exact (he i hi).trans_le (le_max_left _ _)

/-- Every eligible finite cut gives the paper's positive-mass lower bound
for the original arbitrary signed schedule. -/
theorem cut_worstCase_lower (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool)
    (he : Eligible n h mask) (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ENNReal.ofReal ((Λ-1)/(realCutCost n (fun i => max (h i) 0) mask 0 Λ)^2) ≤
      Problem.worstCase (List.ofFn h) := by
  let S := markedSchedule n h mask he []
  have hbound := ((Glue.mixed_lower_bound S.count S.gaps S.steps S.selected S.tail).2 Λ hΛ).2
  have hs := S.schedule_eq
  have hc := S.cost_eq Λ
  simp only [List.nil_append] at hs
  change realCutCost n (fun i => max (h i) 0) mask 0 Λ=_ at hc
  rw [hs,← hc] at hbound
  exact hbound

/-- Minimizing the actual cut cost retains the lower bound for the original
signed schedule. -/
theorem minimum_worstCase_lower (n : ℕ) (h : Fin n → ℝ) (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ENNReal.ofReal ((Λ-1)/(minimumValue n (fun i => max (h i) 0) Λ)^2) ≤
      Problem.worstCase (List.ofFn h) := by
  obtain ⟨mask,he,hcost⟩ := cutValue_real_attained n (fun i => max (h i) 0) Λ
    (fun i => le_max_right _ _) (by linarith)
  have hbound := cut_worstCase_lower n h mask ((eligible_positive_part n h mask).mp he) Λ hΛ
  have hreal := congrArg ENNReal.toReal hcost
  rw [ENNReal.toReal_ofReal (realCutCost_positive n _ mask 0 Λ
    (fun i => le_max_right _ _) le_rfl (by linarith) he).le] at hreal
  change minimumValue n (fun i => max (h i) 0) Λ=realCutCost n (fun i => max (h i) 0) mask 0 Λ at hreal
  rw [hreal]
  exact hbound

/-- The genuine capacity bound applies to every signed schedule without any
positivity assumption on its original steps. -/
theorem capacity_worstCase_lower (n : ℕ) (h : Fin n → ℝ) (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ENNReal.ofReal ((Λ-1)/(capacityValue n Λ)^2) ≤ Problem.worstCase (List.ofFn h) := by
  have hmin := minimum_worstCase_lower n h Λ hΛ
  have hpos := minimumValue_positive n (fun i => max (h i) 0) Λ
  have hbound := minimum_le_capacity n (fun i => max (h i) 0) Λ (fun i => le_max_right _ _) (by linarith)
  have hsquare : (minimumValue n (fun i => max (h i) 0) Λ)^2 ≤ (capacityValue n Λ)^2 := by nlinarith
  have hfrac := div_le_div_of_nonneg_left (by linarith : 0 ≤ Λ-1) (sq_pos_of_pos hpos) hsquare
  exact (ENNReal.ofReal_le_ofReal hfrac).trans hmin

end
end SilverAudit.Capacity
