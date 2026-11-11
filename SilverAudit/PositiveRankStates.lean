-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ThresholdLogBound

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 2000000

theorem rankOrder_positive_part (n : ℕ) (h : Fin n → ℝ) :
    rankOrder n (fun i => max (h i) 0)=rankOrder n h := by
  unfold rankOrder
  congr 1 <;> simp only [max_assoc,max_self]

theorem rankedValue_positive_part (n : ℕ) (h : Fin n → ℝ) :
    rankedValue n (fun i => max (h i) 0)=rankedValue n h := by
  funext i
  unfold rankedValue
  rw [rankOrder_positive_part]
  simp only [max_assoc,max_self]

theorem rankMask_positive_part (n K : ℕ) (h : Fin n → ℝ) :
    rankMask n (fun i => max (h i) 0) K=rankMask n h K := by
  unfold rankMask
  rw [rankOrder_positive_part]

theorem prefixMax_positive_part (xs : List ℝ) :
    prefixMax (xs.map (fun x => max x 0))=positiveMass xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,prefixMax,ih]
    change max 0 (max x 0+positiveMass xs)=max x 0+positiveMass xs
    exact max_eq_right (add_nonneg (le_max_right _ _) (positiveMass_nonneg _))

theorem cutGapLists_positive_part (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (acc : List ℝ) :
    cutGapLists n (fun i => max (h i) 0) mask (acc.map (fun x => max x 0))=
      (cutGapLists n h mask acc).map (fun gap => gap.map (fun x => max x 0)) := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    rw [cutGapLists,cutGapLists]
    split_ifs with hm
    · rw [List.map_cons]
      have hh := ih (fun i => h i.succ) (fun i => mask i.succ) []
      simpa only [List.map_nil] using congrArg (fun gs : List (List ℝ) => acc.map (fun x => max x 0)::gs) hh
    · have hh := ih (fun i => h i.succ) (fun i => mask i.succ) (acc++[h 0])
      simpa only [List.map_append,List.map_singleton] using hh

theorem padded_mass_product_positive_part (gaps : List (List ℝ)) (B Λ : ℝ) (hB : 0 < B) (hΛ : 0 ≤ Λ) :
    (paddedGapMasses gaps B Λ).prod ≤
      (paddedGapMasses (gaps.map (fun gap => gap.map (fun x => max x 0))) B Λ).prod := by
  induction gaps with
  | nil => rfl
  | cons gap rest ih =>
    rw [List.map_cons,paddedGapMasses_head,paddedGapMasses_head,List.prod_cons,List.prod_cons]
    have hterm : terminalPadding (rest.map (fun gap => gap.map (fun x => max x 0))) Λ=terminalPadding rest Λ := by
      cases rest <;> rfl
    rw [prefixMax_positive_part,hterm]
    have hhead : prefixMax gap+B+terminalPadding rest Λ ≤ positiveMass gap+B+terminalPadding rest Λ := by
      linarith [prefixMax_le_positiveMass gap]
    have hrest0 : 0 ≤ (paddedGapMasses rest B Λ).prod := (list_product_positive _ (paddedGapMasses_positive _ B Λ hB hΛ)).le
    have hnew0 : 0 ≤ positiveMass gap+B+terminalPadding rest Λ :=
      add_nonneg (add_nonneg (positiveMass_nonneg _) hB.le) (terminalPadding_nonnegative _ Λ hΛ)
    exact mul_le_mul hhead ih hrest0 hnew0

/-- Positive-part replacement increases the actual padded logarithmic cut
cost while preserving every selected pivot. -/
theorem cutLog_le_positive_part (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (B Λ : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hsel : ∀ i, mask i=true → B < h i) :
    cutLog n h mask B Λ ≤ cutLog n (fun i => max (h i) 0) mask B Λ := by
  have hgap := cutGapLists_positive_part n h mask []
  simp only [List.map_nil] at hgap
  have hmass := padded_mass_product_positive_part (cutGapLists n h mask []) B Λ (by linarith) hΛ
  rw [← hgap] at hmass
  have hden : (cutPivots n (fun i => max (h i) 0) mask B).prod=(cutPivots n h mask B).prod := by
    unfold cutPivots
    rw [selectedSteps_prod_map,selectedSteps_prod_map]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : mask i=true
    · have hp : 0 ≤ h i := by linarith [hsel i hi]
      simp [hi,max_eq_left hp]
    · simp [hi]
  have hd : 0 < (cutPivots n h mask B).prod := list_product_positive _ (cutPivots_positive n h mask B hsel)
  have hn : 0 < (cutMasses n h mask B Λ).prod := list_product_positive _ (cutMasses_positive n h mask B Λ (by linarith) hΛ)
  unfold cutLog logCost
  rw [hden]
  exact Real.log_le_log (div_pos hn hd) (div_le_div_of_nonneg_right hmass hd.le)

end
end SilverAudit.Bands
