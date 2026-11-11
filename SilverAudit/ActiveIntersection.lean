-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ActiveCuts

namespace SilverAudit.Capacity
noncomputable section
set_option maxHeartbeats 1200000

def commonMask {n : ℕ} (F : Finset (Fin n → Bool)) : Fin n → Bool :=
  fun i => decide (∀ mask ∈ F, mask i=true)

theorem commonMask_selected {n : ℕ} (F : Finset (Fin n → Bool)) (i : Fin n) :
    commonMask F i=true ↔ ∀ mask ∈ F, mask i=true := by simp [commonMask]

theorem commonMask_singleton {n : ℕ} (mask : Fin n → Bool) : commonMask {mask}=mask := by
  funext i
  simp [commonMask]

theorem commonMask_insert {n : ℕ} (F : Finset (Fin n → Bool)) (mask : Fin n → Bool) :
    commonMask (insert mask F)=maskMeet mask (commonMask F) := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [commonMask,maskMeet]

theorem commonMask_le_member {n : ℕ} (F : Finset (Fin n → Bool)) (mask : Fin n → Bool) (hm : mask ∈ F) :
    MaskLE (commonMask F) mask := fun i hi => (commonMask_selected F i).mp hi mask hm

/-- The finite intersection of any nonempty family of nonempty minimizing
cuts is again a nonempty minimizing cut. -/
theorem active_common_intersection (n : ℕ) (h : Fin n → ℝ) (Λ : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hΛ : 0 ≤ Λ) (F : Finset (Fin n → Bool)) (hF : F.Nonempty)
    (hA : ∀ mask ∈ F, Active n h Λ mask) (hN : ∀ mask ∈ F, MaskNonempty mask) :
    Active n h Λ (commonMask F) ∧ MaskNonempty (commonMask F) := by
  induction hF using Finset.Nonempty.cons_induction with
  | singleton mask =>
    rw [commonMask_singleton]
    exact ⟨hA mask (by simp),hN mask (by simp)⟩
  | cons mask F hm hF ih =>
    have hATail : ∀ s ∈ F, Active n h Λ s := fun s hs => hA s (by simp [hs])
    have hNTail : ∀ s ∈ F, MaskNonempty s := fun s hs => hN s (by simp [hs])
    obtain ⟨hI,hIN⟩ := ih hATail hNTail
    have hmA := hA mask (by simp)
    have hmN := hN mask (by simp)
    rw [Finset.cons_eq_insert,commonMask_insert]
    exact ⟨(active_meet_join n h mask (commonMask F) Λ hh hΛ hmA hI).1,
      active_meet_nonempty n h mask (commonMask F) Λ hh hΛ hmA hI hmN hIN⟩

theorem active_common_index (n : ℕ) (h : Fin n → ℝ) (Λ : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hΛ : 0 ≤ Λ) (F : Finset (Fin n → Bool)) (hF : F.Nonempty)
    (hA : ∀ mask ∈ F, Active n h Λ mask) (hN : ∀ mask ∈ F, MaskNonempty mask) :
    ∃ i : Fin n, ∀ mask ∈ F, mask i=true := by
  obtain ⟨hI,⟨i,hi⟩⟩ := active_common_intersection n h Λ hh hΛ F hF hA hN
  exact ⟨i,(commonMask_selected F i).mp hi⟩

end
end SilverAudit.Capacity
