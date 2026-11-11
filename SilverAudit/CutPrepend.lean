-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CapacityBasics

namespace SilverAudit.Capacity
noncomputable section
set_option maxHeartbeats 1200000

theorem phi_gap_factor (s q : ℝ) (hs : 0 ≤ s) (hq : 0 ≤ q) :
    ArcCost.phi (s+q) ≤ (1+q)*ArcCost.phi s := by
  have h := ArcCost.phi_upper_increment s q hs hq
  have hbase := ArcCost.phi_lower s hs
  nlinarith [mul_nonneg hq (show 0 ≤ ArcCost.phi s-2 by linarith)]

theorem realCutCost_gap_factor (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (acc q Λ : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hacc : 0 ≤ acc) (hq : 0 ≤ q) (hΛ : 0 ≤ Λ) (he : Eligible n h mask) :
    realCutCost n h mask (acc+q) Λ ≤ (1+q)*realCutCost n h mask acc Λ := by
  induction n generalizing acc with
  | zero =>
    change ArcCost.phi (acc+q+Λ) ≤ (1+q)*ArcCost.phi (acc+Λ)
    rw [show acc+q+Λ=(acc+Λ)+q by ring]
    exact phi_gap_factor _ q (add_nonneg hacc hΛ) hq
  | succ n ih =>
    obtain ⟨h0,hs⟩ := (eligible_succ n h mask).mp he
    rw [realCutCost,realCutCost]
    split_ifs with hm
    · have hp := phi_gap_factor acc q hacc hq
      have ht := realCutCost_positive n (fun i => h i.succ) (fun i => mask i.succ) 0 Λ
        (fun i => hh i.succ) le_rfl hΛ hs
      have hd := sub_pos.mpr (h0 hm)
      have hmull := mul_le_mul_of_nonneg_right hp (div_nonneg ht.le hd.le)
      simpa only [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using hmull
    · rw [show acc+q+h 0=(acc+h 0)+q by ring]
      exact ih (fun i => h i.succ) (fun i => mask i.succ) (acc+h 0) (fun i => hh i.succ) (add_nonneg hacc (hh 0)) hs

/-- Leaving a new first step unselected changes the minimum by at most its
explicit gap factor. -/
theorem cutValue_prepend_le (n : ℕ) (h : Fin n → ℝ) (q Λ : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hq : 0 ≤ q) (hΛ : 0 ≤ Λ) :
    cutValue (n+1) (Fin.cons q h) Λ ≤ ENNReal.ofReal (1+q)*cutValue n h Λ := by
  obtain ⟨mask,he,hval⟩ := cutValue_real_attained n h Λ hh hΛ
  have hcut := cutValue_le_cut (n+1) (Fin.cons q h) Λ (Fin.cons false mask)
  simp only [cutCost,Fin.cons_zero,Fin.cons_succ,Bool.false_eq_true,ite_false,zero_add] at hcut
  rw [cutCost_eq_ofReal n h mask q Λ hh hq hΛ he] at hcut
  have hfactor := realCutCost_gap_factor n h mask 0 q Λ hh le_rfl hq hΛ he
  simp only [zero_add] at hfactor
  rw [hval]
  have hreal := ENNReal.ofReal_le_ofReal hfactor
  rw [ENNReal.ofReal_mul (show 0 ≤ 1+q by linarith)] at hreal
  exact hcut.trans hreal

/-- Selecting a new first step gives the exact checkpoint factor times the
optimal suffix cost. -/
theorem cutValue_select_head_le (n : ℕ) (h : Fin n → ℝ) (q Λ : ℝ) (hq : 2 < q) :
    cutValue (n+1) (Fin.cons q h) Λ ≤
      (ENNReal.ofReal (ArcCost.phi 0)/ENNReal.ofReal (q-2))*cutValue n h Λ := by
  obtain ⟨mask,he,hfinite⟩ := cutValue_attained n h Λ
  have hcut := cutValue_le_cut (n+1) (Fin.cons q h) Λ (Fin.cons true mask)
  simp only [cutCost,Fin.cons_zero,Fin.cons_succ,ite_true] at hcut
  rw [ArcCost.nonnegativePhi_eq 0 le_rfl,max_eq_left (sub_pos.mpr hq).le,he] at hcut
  exact hcut

end
end SilverAudit.Capacity
