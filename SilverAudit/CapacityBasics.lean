-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CutRealCost

namespace SilverAudit.Capacity
noncomputable section
set_option maxHeartbeats 1000000

theorem cutValue_le_phi_sum (n : ℕ) (h : Fin n → ℝ) (Λ : ℝ) (hh : ∀ i, 0 ≤ h i) (hΛ : 0 ≤ Λ) :
    cutValue n h Λ ≤ ENNReal.ofReal (ArcCost.phi ((List.ofFn h).sum+Λ)) := by
  have hsum : 0 ≤ (List.ofFn h).sum := List.sum_nonneg (fun x hx => by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact hh i)
  have h := cutValue_le_empty n h Λ
  rw [ArcCost.nonnegativePhi_eq _ (add_nonneg hsum hΛ)] at h
  exact h

theorem cutCost_zero_lower (n : ℕ) (mask : Fin n → Bool) (acc Λ : ℝ) (hacc : 0 ≤ acc) (hΛ : 0 ≤ Λ) :
    ENNReal.ofReal (ArcCost.phi (acc+Λ)) ≤ cutCost n (fun _ => 0) mask acc Λ := by
  induction n generalizing acc with
  | zero => rw [cutCost,ArcCost.nonnegativePhi_eq _ (add_nonneg hacc hΛ)]
  | succ n ih =>
    rw [cutCost]
    split_ifs
    · have hnum : ENNReal.ofReal (ArcCost.nonnegativePhi acc) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (ArcCost.nonnegativePhi_positive acc)).ne'
      norm_num only [sub_zero,show max ((0 : ℝ)-2) 0=0 by norm_num,show max (-2 : ℝ) 0=0 by norm_num,ENNReal.ofReal_zero]
      rw [ENNReal.div_zero hnum,ENNReal.top_mul (cutCost_positive n _ _ 0 Λ).ne']
      exact le_top
    · simpa only [add_zero] using ih (fun i => mask i.succ) acc hacc

theorem cutValue_zero (n : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    cutValue n (fun _ => 0) Λ=ENNReal.ofReal (ArcCost.phi Λ) := by
  apply le_antisymm
  · have h := cutValue_le_phi_sum n (fun _ => 0) Λ (fun _ => le_rfl) hΛ
    simpa using h
  · apply Finset.le_inf' _ _
    intro mask hm
    have h := cutCost_zero_lower n mask 0 Λ le_rfl hΛ
    simpa only [zero_add] using h

theorem capacity_lower_phi (n : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    ENNReal.ofReal (ArcCost.phi Λ) ≤ capacity n Λ := by
  rw [← cutValue_zero n Λ hΛ]
  unfold capacity
  exact le_iSup (fun h : {h : Fin n → ℝ // ∀ i, 0 ≤ h i} => cutValue n h.val Λ)
    ⟨(fun _ => 0),fun _ => le_rfl⟩

theorem capacity_zero (Λ : ℝ) (hΛ : 0 ≤ Λ) : capacity 0 Λ=ENNReal.ofReal (ArcCost.phi Λ) := by
  apply le_antisymm
  · apply iSup_le
    intro h
    rw [cutValue_zero_length,ArcCost.nonnegativePhi_eq Λ hΛ]
  · exact capacity_lower_phi 0 Λ hΛ

end
end SilverAudit.Capacity
