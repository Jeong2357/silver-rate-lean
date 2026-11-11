-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CutWorstCase

namespace SilverAudit.Capacity
noncomputable section
set_option maxHeartbeats 1600000

/-- A quantitatively small actual worst-case error forces the mixed floor
simultaneously for every eligible positive-mass cut. -/
theorem small_error_minimum_floor (n : ℕ) (h : Fin n → ℝ) (Λ : ℝ) (hΛ : 2 ≤ Λ)
    (herror : Problem.worstCase (List.ofFn h) ≤ ENNReal.ofReal (1/(2*Λ))) :
    Λ ≤ minimumValue n (fun i => max (h i) 0) Λ := by
  have hΛ0 : 0 < Λ := by linarith
  have hpos := minimumValue_positive n (fun i => max (h i) 0) Λ
  have hbound := (minimum_worstCase_lower n h Λ (by linarith)).trans herror
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_ofReal (div_nonneg (by linarith) (sq_nonneg _)),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/(2*Λ))] at hr
  have hprod := (div_le_div_iff₀ (sq_pos_of_pos hpos) (by linarith : 0 < 2*Λ)).mp hr
  nlinarith

/-- Each eligible positive-mass cut satisfies the same floor. -/
theorem small_error_cut_floor (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool)
    (he : Eligible n h mask) (Λ : ℝ) (hΛ : 2 ≤ Λ)
    (herror : Problem.worstCase (List.ofFn h) ≤ ENNReal.ofReal (1/(2*Λ))) :
    Λ ≤ realCutCost n (fun i => max (h i) 0) mask 0 Λ :=
  (small_error_minimum_floor n h Λ hΛ herror).trans
    (minimumValue_le_cost n _ mask Λ (fun i => le_max_right _ _) (by linarith)
      ((eligible_positive_part n h mask).mpr he))

/-- The exact split upper bound holds at any checkpoint, independently of
whether its singleton cut is active. -/
theorem minimum_checkpoint_bound (n : ℕ) (h : Fin n → ℝ) (j : Fin n) (Λ : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hj : 2 < h j) (hΛ : 0 ≤ Λ) (S : CheckpointSplit h j) :
    minimumValue n h Λ*(h j-2) ≤
      capacityValue S.leftSize 0*capacityValue S.rightSize Λ := by
  obtain ⟨s,hs⟩ := active_exists S.leftSize S.left 0 (S.left_nonneg hh) le_rfl
  obtain ⟨t,ht⟩ := active_exists S.rightSize S.right Λ (S.right_nonneg hh) hΛ
  have hm := minimumValue_le_cost n h (S.lift s t) Λ hh hΛ (S.eligible s t hj hs.1 ht.1)
  rw [S.factor,hs.2,ht.2] at hm
  have hp := (le_div_iff₀ (sub_pos.mpr hj)).mp hm
  have hL := minimum_le_capacity S.leftSize S.left 0 (S.left_nonneg hh) le_rfl
  have hR := minimum_le_capacity S.rightSize S.right Λ (S.right_nonneg hh) hΛ
  exact hp.trans (mul_le_mul hL hR (minimumValue_positive _ _ _).le (capacityValue_positive _ 0 le_rfl).le)

end
end SilverAudit.Capacity
