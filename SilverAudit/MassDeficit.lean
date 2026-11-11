-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ThresholdIntegrable

namespace SilverAudit.Bands
open Capacity SignedIntervals Set
noncomputable section
set_option maxHeartbeats 2400000

/-- Literal sum of the logarithmic positive/signed mass ratios over all gaps. -/
def gapMassDeficit : List (List ℝ) → ℝ → ℝ → ℝ
  | [],_,_ => 0
  | gap::rest,B,Λ =>
      Real.log ((positiveMass gap+B+terminalPadding rest Λ)/(prefixMax gap+B+terminalPadding rest Λ))+
        gapMassDeficit rest B Λ

theorem gapMassDeficit_nonneg (gaps : List (List ℝ)) (B Λ : ℝ) (hB : 0 < B) (hΛ : 0 ≤ Λ) :
    0 ≤ gapMassDeficit gaps B Λ := by
  induction gaps with
  | nil => rfl
  | cons gap rest ih =>
    have hd : 0 < prefixMax gap+B+terminalPadding rest Λ :=
      add_pos_of_pos_of_nonneg (by linarith [prefixMax_nonneg gap]) (terminalPadding_nonnegative rest Λ hΛ)
    have hle : prefixMax gap+B+terminalPadding rest Λ ≤ positiveMass gap+B+terminalPadding rest Λ := by
      linarith [prefixMax_le_positiveMass gap]
    have hlog : 0 ≤ Real.log ((positiveMass gap+B+terminalPadding rest Λ)/(prefixMax gap+B+terminalPadding rest Λ)) :=
      Real.log_nonneg ((one_le_div hd).mpr hle)
    exact add_nonneg hlog ih

theorem gapMassDeficit_log_products (gaps : List (List ℝ)) (B Λ : ℝ) (hB : 0 < B) (hΛ : 0 ≤ Λ) :
    gapMassDeficit gaps B Λ=
      Real.log (paddedGapMasses (gaps.map (fun gap => gap.map (fun x => max x 0))) B Λ).prod-
      Real.log (paddedGapMasses gaps B Λ).prod := by
  induction gaps with
  | nil => simp [gapMassDeficit,paddedGapMasses]
  | cons gap rest ih =>
    have hterm : terminalPadding (rest.map (fun gap => gap.map (fun x => max x 0))) Λ=terminalPadding rest Λ := by
      cases rest <;> rfl
    have hd : 0 < prefixMax gap+B+terminalPadding rest Λ :=
      add_pos_of_pos_of_nonneg (by linarith [prefixMax_nonneg gap]) (terminalPadding_nonnegative rest Λ hΛ)
    have hn : 0 < positiveMass gap+B+terminalPadding rest Λ :=
      add_pos_of_pos_of_nonneg (by linarith [positiveMass_nonneg gap]) (terminalPadding_nonnegative rest Λ hΛ)
    have hr := list_product_positive _ (paddedGapMasses_positive rest B Λ hB hΛ)
    have hrp := list_product_positive _ (paddedGapMasses_positive (rest.map (fun gap => gap.map (fun x => max x 0))) B Λ hB hΛ)
    rw [gapMassDeficit,List.map_cons,paddedGapMasses_head,paddedGapMasses_head,
      List.prod_cons,List.prod_cons,prefixMax_positive_part,hterm,Real.log_div hn.ne' hd.ne',ih,
      Real.log_mul hn.ne' hrp.ne',Real.log_mul hd.ne' hr.ne']
    ring

theorem cutPivots_positive_part (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (B : ℝ)
    (hsel : ∀ i,mask i=true → 0 ≤ h i) :
    (cutPivots n (fun i => max (h i) 0) mask B).prod=(cutPivots n h mask B).prod := by
  unfold cutPivots
  rw [selectedSteps_prod_map,selectedSteps_prod_map]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases hm : mask i=true
  · simp [hm,max_eq_left (hsel i hm)]
  · simp [hm]

/-- The literal gap deficit is exactly the difference of the actual two
logarithmic cut costs; the selected pivot denominators cancel. -/
theorem gapMassDeficit_cutLog (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (B Λ : ℝ)
    (hB : 0 < B) (hΛ : 0 ≤ Λ) (hsel : ∀ i,mask i=true → B < h i) :
    gapMassDeficit (cutGapLists n h mask []) B Λ=
      cutLog n (fun i => max (h i) 0) mask B Λ-cutLog n h mask B Λ := by
  have hden := cutPivots_positive_part n h mask B (fun i hi => (hB.trans (hsel i hi)).le)
  have hd := list_product_positive _ (cutPivots_positive n h mask B hsel)
  have hn := list_product_positive _ (cutMasses_positive n h mask B Λ hB hΛ)
  have hnp := list_product_positive _ (cutMasses_positive n (fun i => max (h i) 0) mask B Λ hB hΛ)
  have hgap := cutGapLists_positive_part n h mask []
  simp only [List.map_nil] at hgap
  rw [gapMassDeficit_log_products _ B Λ hB hΛ]
  unfold cutLog logCost
  rw [hden,Real.log_div hnp.ne' hd.ne',Real.log_div hn.ne' hd.ne']
  unfold cutMasses
  rw [hgap]
  ring

def rankMassDeficit (n : ℕ) (h : Fin n → ℝ) (K : ℕ) (B Λ : ℝ) : ℝ :=
  gapMassDeficit (cutGapLists n h (rankMask n h K) []) B Λ

def effectiveMassDeficit (n : ℕ) (h : Fin n → ℝ) (B Λ y : ℝ) : ℝ :=
  rankMassDeficit n h (effectiveRankCount n h B y) B Λ

theorem effectiveMassDeficit_difference (n : ℕ) (h : Fin n → ℝ) (B Λ y : ℝ)
    (hB : 0 < B) (hΛ : 0 ≤ Λ) :
    effectiveMassDeficit n h B Λ y=
      effectiveRankLog n (fun i => max (h i) 0) B Λ y-effectiveRankLog n h B Λ y := by
  have hsel : ∀ i,rankMask n h (effectiveRankCount n h B y) i=true → B < h i := by
    intro i hi
    have hri : ((rankOrder n h).symm i).val<effectiveRankCount n h B y := by simpa [rankMask] using hi
    have hb := ((effectiveRankCount_lt_iff n h B y ((rankOrder n h).symm i)).mp hri).1
    simp only [rankedValue,Equiv.apply_symm_apply] at hb
    rcases lt_max_iff.mp hb with hh | hh
    · exact hh
    · linarith
  rw [effectiveMassDeficit,rankMassDeficit,gapMassDeficit_cutLog n h _ B Λ hB hΛ hsel]
  simp only [effectiveRankLog,effectiveRankCount,strictRankCount_positive_part,rankPaddedLog,rankMask_positive_part]

end
end SilverAudit.Bands
