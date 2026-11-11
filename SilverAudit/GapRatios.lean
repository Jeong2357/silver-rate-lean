-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CutFirstGap
import SilverAudit.PhiRegularity

namespace SilverAudit.Capacity
open SilverAudit.ArcCost
noncomputable section
set_option maxHeartbeats 1200000

def gapRatio (g acc : ℝ) : ℝ := phi (acc+g)/phi g

theorem gapRatio_positive (g acc : ℝ) (hg : 0 ≤ g) (ha : 0 ≤ acc) : 0 < gapRatio g acc :=
  div_pos (phi_positive _ (add_nonneg ha hg)) (phi_positive _ hg)

theorem gapRatio_strict_antitone (x y acc : ℝ) (hx : 0 ≤ x) (hxy : x < y) (ha : 0 < acc) :
    gapRatio y acc < gapRatio x acc := by
  have hy : 0 ≤ y := hx.trans hxy.le
  have h := logPhi_decreasing_increment x y acc hx hxy ha
  change Real.log (phi (y+acc))-Real.log (phi y) < Real.log (phi (x+acc))-Real.log (phi x) at h
  rw [add_comm y acc,add_comm x acc] at h
  apply (Real.log_lt_log_iff (gapRatio_positive y acc hy ha.le) (gapRatio_positive x acc hx ha.le)).mp
  unfold gapRatio
  rw [Real.log_div (phi_positive _ (add_nonneg ha.le hy)).ne' (phi_positive _ hy).ne',
    Real.log_div (phi_positive _ (add_nonneg ha.le hx)).ne' (phi_positive _ hx).ne']
  exact h

theorem gapRatio_antitone (x y acc : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (ha : 0 ≤ acc) :
    gapRatio y acc ≤ gapRatio x acc := by
  rcases eq_or_lt_of_le hxy with he | hxy
  · rw [he]
  · rcases eq_or_lt_of_le ha with he | ha
    · subst acc
      unfold gapRatio
      rw [zero_add,zero_add,div_self (phi_positive y (hx.trans hxy.le)).ne',div_self (phi_positive x hx).ne']
    · exact (gapRatio_strict_antitone x y acc hx hxy ha).le

theorem realCutCost_gapRatio (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (acc Λ : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hacc : 0 ≤ acc) (hΛ : 0 ≤ Λ) (he : Eligible n h mask) :
    realCutCost n h mask acc Λ=gapRatio (firstGap n h mask Λ) acc*realCutCost n h mask 0 Λ :=
  realCutCost_firstGap n h mask acc Λ hh hacc hΛ he

/-- Moving the incoming mass preserves a proved cut submodularity inequality.
The proof uses the actual first gaps and actual mass-ratio monotonicity. -/
theorem gap_extension_submod (n : ℕ) (h : Fin n → ℝ) (s t : Fin n → Bool) (acc Λ : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hacc : 0 ≤ acc) (hΛ : 0 ≤ Λ) (hs : Eligible n h s) (ht : Eligible n h t)
    (hzero : realCutCost n h (maskMeet s t) 0 Λ*realCutCost n h (maskJoin s t) 0 Λ ≤
      realCutCost n h s 0 Λ*realCutCost n h t 0 Λ) :
    realCutCost n h (maskMeet s t) acc Λ*realCutCost n h (maskJoin s t) 0 Λ ≤
      realCutCost n h s 0 Λ*realCutCost n h t acc Λ := by
  have hI := eligible_meet h s t hs
  have hU := eligible_join h s t hs ht
  have hgap := firstGap_antitone n h (maskMeet s t) t Λ hh hΛ (maskMeet_le_right s t)
  have hratio := gapRatio_antitone _ _ acc (firstGap_nonnegative n h t Λ hh hΛ) hgap hacc
  have hratioPos := (gapRatio_positive (firstGap n h t Λ) acc (firstGap_nonnegative n h t Λ hh hΛ) hacc).le
  have hcostPos := mul_nonneg (realCutCost_positive n h (maskMeet s t) 0 Λ hh le_rfl hΛ hI).le
    (realCutCost_positive n h (maskJoin s t) 0 Λ hh le_rfl hΛ hU).le
  have h1 := mul_le_mul_of_nonneg_right hratio hcostPos
  have h2 := mul_le_mul_of_nonneg_left hzero hratioPos
  rw [realCutCost_gapRatio n h (maskMeet s t) acc Λ hh hacc hΛ hI,
    realCutCost_gapRatio n h t acc Λ hh hacc hΛ ht]
  nlinarith

theorem maskMeet_disjoint {n : ℕ} (s t : Fin n → Bool) (hd : MaskDisjoint s t) : maskMeet s t=(fun _ => false) := by
  funext i
  cases hs : s i <;> cases ht : t i <;> simp [maskMeet,hs,ht]
  exact hd i ⟨hs,ht⟩

theorem maskMeet_comm {n : ℕ} (s t : Fin n → Bool) : maskMeet s t=maskMeet t s := by
  funext i
  exact Bool.and_comm _ _

theorem maskJoin_comm {n : ℕ} (s t : Fin n → Bool) : maskJoin s t=maskJoin t s := by
  funext i
  exact Bool.or_comm _ _

theorem gap_extension_strict (n : ℕ) (h : Fin n → ℝ) (s t : Fin n → Bool) (acc Λ : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hacc : 0 < acc) (hΛ : 0 ≤ Λ) (hs : Eligible n h s) (ht : Eligible n h t)
    (hd : MaskDisjoint s t) (hn : MaskNonempty t)
    (hzero : realCutCost n h (maskMeet s t) 0 Λ*realCutCost n h (maskJoin s t) 0 Λ ≤
      realCutCost n h s 0 Λ*realCutCost n h t 0 Λ) :
    realCutCost n h (maskMeet s t) acc Λ*realCutCost n h (maskJoin s t) 0 Λ <
      realCutCost n h s 0 Λ*realCutCost n h t acc Λ := by
  have hI := eligible_meet h s t hs
  have hU := eligible_join h s t hs ht
  have hgap : firstGap n h t Λ < firstGap n h (maskMeet s t) Λ := by
    rw [maskMeet_disjoint s t hd]
    exact firstGap_strict_empty n h t Λ hh hΛ ht hn
  have hratio := gapRatio_strict_antitone _ _ acc (firstGap_nonnegative n h t Λ hh hΛ) hgap hacc
  have hratioPos := (gapRatio_positive (firstGap n h t Λ) acc (firstGap_nonnegative n h t Λ hh hΛ) hacc.le).le
  have hcostPos := mul_pos (realCutCost_positive n h (maskMeet s t) 0 Λ hh le_rfl hΛ hI)
    (realCutCost_positive n h (maskJoin s t) 0 Λ hh le_rfl hΛ hU)
  have h1 := mul_lt_mul_of_pos_right hratio hcostPos
  have h2 := mul_le_mul_of_nonneg_left hzero hratioPos
  rw [realCutCost_gapRatio n h (maskMeet s t) acc Λ hh hacc.le hΛ hI,
    realCutCost_gapRatio n h t acc Λ hh hacc.le hΛ ht]
  nlinarith

end
end SilverAudit.Capacity
