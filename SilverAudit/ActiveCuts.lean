-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CutSubmodular

namespace SilverAudit.Capacity
noncomputable section
set_option maxHeartbeats 1400000

def minimumValue (n : ℕ) (h : Fin n → ℝ) (Λ : ℝ) : ℝ := (cutValue n h Λ).toReal

def Active (n : ℕ) (h : Fin n → ℝ) (Λ : ℝ) (mask : Fin n → Bool) : Prop :=
  Eligible n h mask ∧ realCutCost n h mask 0 Λ=minimumValue n h Λ

theorem minimumValue_positive (n : ℕ) (h : Fin n → ℝ) (Λ : ℝ) : 0 < minimumValue n h Λ :=
  ENNReal.toReal_pos (cutValue_positive n h Λ).ne' (cutValue_ne_top n h Λ)

theorem minimumValue_le_cost (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (Λ : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hΛ : 0 ≤ Λ) (he : Eligible n h mask) :
    minimumValue n h Λ ≤ realCutCost n h mask 0 Λ := by
  have hbound := cutValue_le_cut n h Λ mask
  rw [cutCost_eq_ofReal n h mask 0 Λ hh le_rfl hΛ he] at hbound
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_ofReal (realCutCost_positive n h mask 0 Λ hh le_rfl hΛ he).le] at hreal
  exact hreal

theorem active_exists (n : ℕ) (h : Fin n → ℝ) (Λ : ℝ) (hh : ∀ i, 0 ≤ h i) (hΛ : 0 ≤ Λ) :
    ∃ mask : Fin n → Bool, Active n h Λ mask := by
  obtain ⟨mask,he,hval⟩ := cutValue_real_attained n h Λ hh hΛ
  have hreal := congrArg ENNReal.toReal hval
  rw [ENNReal.toReal_ofReal (realCutCost_positive n h mask 0 Λ hh le_rfl hΛ he).le] at hreal
  exact ⟨mask,he,hreal.symm⟩

theorem active_meet_join (n : ℕ) (h : Fin n → ℝ) (s t : Fin n → Bool) (Λ : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hΛ : 0 ≤ Λ) (hs : Active n h Λ s) (ht : Active n h Λ t) :
    Active n h Λ (maskMeet s t) ∧ Active n h Λ (maskJoin s t) := by
  have hI := eligible_meet h s t hs.1
  have hU := eligible_join h s t hs.1 ht.1
  have hminI := minimumValue_le_cost n h (maskMeet s t) Λ hh hΛ hI
  have hminU := minimumValue_le_cost n h (maskJoin s t) Λ hh hΛ hU
  have hJ := minimumValue_positive n h Λ
  have hcostI := realCutCost_positive n h (maskMeet s t) 0 Λ hh le_rfl hΛ hI
  have hcostU := realCutCost_positive n h (maskJoin s t) 0 Λ hh le_rfl hΛ hU
  have hprod := cut_submodular n h s t 0 Λ hh le_rfl hΛ hs.1 ht.1
  rw [hs.2,ht.2] at hprod
  have hIupper : realCutCost n h (maskMeet s t) 0 Λ ≤ minimumValue n h Λ := by
    by_contra hn
    have hlt : minimumValue n h Λ < realCutCost n h (maskMeet s t) 0 Λ := lt_of_not_ge hn
    have h1 := mul_lt_mul_of_pos_left hlt hJ
    have h2 := mul_le_mul_of_nonneg_left hminU hcostI.le
    nlinarith
  have hUupper : realCutCost n h (maskJoin s t) 0 Λ ≤ minimumValue n h Λ := by
    by_contra hn
    have hlt : minimumValue n h Λ < realCutCost n h (maskJoin s t) 0 Λ := lt_of_not_ge hn
    have h1 := mul_lt_mul_of_pos_left hlt hJ
    have h2 := mul_le_mul_of_nonneg_right hminI hcostU.le
    nlinarith
  exact ⟨⟨hI,le_antisymm hIupper hminI⟩,⟨hU,le_antisymm hUupper hminU⟩⟩

theorem active_nondisjoint (n : ℕ) (h : Fin n → ℝ) (s t : Fin n → Bool) (Λ : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hΛ : 0 ≤ Λ) (hs : Active n h Λ s) (ht : Active n h Λ t)
    (hns : MaskNonempty s) (hnt : MaskNonempty t) : ¬MaskDisjoint s t := by
  intro hd
  have hstrict := cut_strict_disjoint n h s t 0 Λ hh le_rfl hΛ hs.1 ht.1 hd hns hnt
  rw [hs.2,ht.2] at hstrict
  have he : Eligible n h (fun _ => false) := fun i hi => False.elim (Bool.false_ne_true hi)
  have hU := eligible_join h s t hs.1 ht.1
  have hminE := minimumValue_le_cost n h (fun _ => false) Λ hh hΛ he
  have hminU := minimumValue_le_cost n h (maskJoin s t) Λ hh hΛ hU
  have hJ := minimumValue_positive n h Λ
  have hcostE := realCutCost_positive n h (fun _ => false) 0 Λ hh le_rfl hΛ he
  have hprod := mul_le_mul hminE hminU hJ.le hcostE.le
  nlinarith

theorem active_meet_nonempty (n : ℕ) (h : Fin n → ℝ) (s t : Fin n → Bool) (Λ : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hΛ : 0 ≤ Λ) (hs : Active n h Λ s) (ht : Active n h Λ t)
    (hns : MaskNonempty s) (hnt : MaskNonempty t) : MaskNonempty (maskMeet s t) := by
  by_contra hn
  apply active_nondisjoint n h s t Λ hh hΛ hs ht hns hnt
  intro i hi
  apply hn
  exact ⟨i,by simp [maskMeet,hi.1,hi.2]⟩

end
end SilverAudit.Capacity
