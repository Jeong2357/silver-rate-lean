-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.SignedCutCost
import SilverAudit.PhiPaddedUpper

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 1800000

theorem paddedGapMasses_add_pad (gaps : List (List ℝ)) (B Λ : ℝ) :
    (paddedGapMasses gaps 0 Λ).map (fun x => x+B)=paddedGapMasses gaps B Λ := by
  induction gaps with
  | nil => rfl
  | cons gap rest ih =>
    rw [paddedGapMasses_head,paddedGapMasses_head,List.map_cons,ih]
    congr 1
    ring

theorem paddedGapMasses_length (gaps : List (List ℝ)) (B Λ : ℝ) :
    (paddedGapMasses gaps B Λ).length=gaps.length := by
  induction gaps with
  | nil => rfl
  | cons gap rest ih => rw [paddedGapMasses_head,List.length_cons,ih,List.length_cons]

theorem cutGapLists_length (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (acc : List ℝ) :
    (cutGapLists n h mask acc).length=(selectedSteps n h mask).length+1 := by
  induction n generalizing acc with
  | zero => simp [cutGapLists,selectedSteps]
  | succ n ih =>
    rw [cutGapLists,selectedSteps]
    split_ifs with hm
    · simp only [List.length_cons,ih]
    · exact ih _ _ _

theorem paddedGapMasses_nonnegative (gaps : List (List ℝ)) (B Λ : ℝ) (hB : 0 ≤ B) (hΛ : 0 ≤ Λ) :
    ∀ x ∈ paddedGapMasses gaps B Λ, 0 ≤ x := by
  induction gaps with
  | nil => simp [paddedGapMasses]
  | cons gap rest ih =>
    rw [paddedGapMasses_head]
    intro x hx
    rcases List.mem_cons.mp hx with he | hx
    · subst x
      exact add_nonneg (add_nonneg (prefixMax_nonneg _) hB) (terminalPadding_nonnegative _ Λ hΛ)
    · exact ih x hx

theorem list_phi_product_bound (xs : List ℝ) (B δ : ℝ) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hxs : ∀ x ∈ xs, 0 ≤ x) (hφ : ∀ s : ℝ, 0 ≤ s → ArcCost.phi s ≤ (1+δ)*(s+B)) :
    (xs.map ArcCost.phi).prod ≤ (1+δ)^xs.length*(xs.map (fun x => x+B)).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := hxs x (by simp)
    have htail : ∀ y ∈ xs, 0 ≤ y := fun y hy => hxs y (by simp [hy])
    have hprod : 0 ≤ (xs.map ArcCost.phi).prod := by
      apply List.prod_nonneg
      intro y hy
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      exact (ArcCost.phi_positive z (htail z hz)).le
    have hm := mul_le_mul (hφ x hx) (ih htail) hprod (mul_nonneg (by linarith) (add_nonneg hx hB))
    simpa only [List.map_cons,List.prod_cons,List.length_cons,pow_succ,mul_assoc,mul_left_comm,mul_comm] using hm

theorem list_pivot_product_mono (xs : List ℝ) (B : ℝ) (hB : 2 ≤ B) (hxs : ∀ x ∈ xs, B < x) :
    (xs.map (fun x => x-B)).prod ≤ (xs.map (fun x => x-2)).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := hxs x (by simp)
    have ht : ∀ y ∈ xs, B < y := fun y hy => hxs y (by simp [hy])
    have htailpos : 0 ≤ (xs.map (fun y => y-B)).prod := by
      apply List.prod_nonneg
      intro y hy
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      exact (sub_pos.mpr (ht z hz)).le
    simp only [List.map_cons,List.prod_cons]
    exact mul_le_mul (by linarith : x-B ≤ x-2) (ih ht) htailpos (by linarith)

end
end SilverAudit.Bands
