-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CutGapPartition

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 1800000

/-- Terminal padding is added exactly to the final literal gap. -/
def paddedGapMasses : List (List ℝ) → ℝ → ℝ → List ℝ
  | [],_,_ => []
  | [gap],B,Λ => [prefixMax gap+B+Λ]
  | gap::next::rest,B,Λ => (prefixMax gap+B)::paddedGapMasses (next::rest) B Λ

def terminalPadding (after : List (List ℝ)) (Λ : ℝ) : ℝ := if after=[] then Λ else 0

theorem terminalPadding_nonnegative (after : List (List ℝ)) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    0 ≤ terminalPadding after Λ := by unfold terminalPadding; split_ifs <;> linarith

theorem paddedGapMasses_cons (gap : List ℝ) (rest : List (List ℝ)) (B Λ : ℝ) (hr : rest ≠ []) :
    paddedGapMasses (gap::rest) B Λ=(prefixMax gap+B)::paddedGapMasses rest B Λ := by
  cases rest with
  | nil => exact False.elim (hr rfl)
  | cons next rest => rfl

theorem paddedGapMasses_head (gap : List ℝ) (rest : List (List ℝ)) (B Λ : ℝ) :
    paddedGapMasses (gap::rest) B Λ=
      (prefixMax gap+B+terminalPadding rest Λ)::paddedGapMasses rest B Λ := by
  cases rest with
  | nil => rfl
  | cons next rest => simp [paddedGapMasses,terminalPadding]

theorem paddedGapMasses_append (before after : List (List ℝ)) (B Λ : ℝ) (ha : after ≠ []) :
    paddedGapMasses (before++after) B Λ=
      (before.map (fun gap => prefixMax gap+B))++paddedGapMasses after B Λ := by
  induction before with
  | nil => rfl
  | cons gap before ih =>
    have hne : before++after ≠ [] := fun he => ha (List.append_eq_nil_iff.mp he).2
    rw [List.cons_append,paddedGapMasses_cons gap (before++after) B Λ hne,ih]
    rfl

theorem paddedGapMasses_positive (gaps : List (List ℝ)) (B Λ : ℝ) (hB : 0 < B) (hΛ : 0 ≤ Λ) :
    ∀ x ∈ paddedGapMasses gaps B Λ, 0 < x := by
  induction gaps with
  | nil => simp [paddedGapMasses]
  | cons gap rest ih =>
    rw [paddedGapMasses_head]
    intro x hx
    rcases List.mem_cons.mp hx with he | hx
    · subst x
      have ht := terminalPadding_nonnegative rest Λ hΛ
      have hm := prefixMax_nonneg gap
      linarith
    · exact ih x hx

/-- The exact signed padded masses of any actual checkpoint insertion have
precisely the local parent/children form used by the padded split lemma. -/
theorem paddedCut_insertion (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (j : Fin n)
    (hj : mask j=false) (acc : List ℝ) (B Λ : ℝ) (hΛ : 0 ≤ Λ) :
    ∃ (left right : List ℝ) (padding : ℝ) (before after : List ℝ), 0 ≤ padding ∧
      paddedGapMasses (cutGapLists n h mask acc) B Λ=
        before++(prefixMax (left++h j::right)+B+padding)::after ∧
      paddedGapMasses (cutGapLists n h (Function.update mask j true) acc) B Λ=
        before++(prefixMax left+B)::(prefixMax right+B+padding)::after := by
  obtain ⟨L,R,left,right,hOld,hNew⟩ := cutGapLists_insert n h mask j hj acc
  refine ⟨left,right,terminalPadding R Λ,L.map (fun gap => prefixMax gap+B),paddedGapMasses R B Λ,
    terminalPadding_nonnegative R Λ hΛ,?_,?_⟩
  · rw [hOld,paddedGapMasses_append L _ B Λ (by simp),paddedGapMasses_head]
  · rw [hNew,paddedGapMasses_append L _ B Λ (by simp),paddedGapMasses_cons left _ B Λ (by simp),paddedGapMasses_head]

end
end SilverAudit.Bands
