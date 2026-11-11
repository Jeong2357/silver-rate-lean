-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.MaximizerPair

namespace SilverAudit.Capacity
noncomputable section
set_option maxHeartbeats 1600000

def singletonMask {n : ℕ} (j : Fin n) : Fin n → Bool := fun i => decide (i=j)

/-- The actual finite-family intersection argument gives an active singleton
cut, rather than assuming a binary recurrence for the capacity. -/
theorem maximizer_principal (n : ℕ) (h : Fin (n+1) → ℝ) (Λ : ℝ)
    (hh : ∀ k, 0 ≤ h k) (hΛ : 0 ≤ Λ)
    (hmax : ∀ g : Fin (n+1) → ℝ, (∀ k, 0 ≤ g k) → cutValue (n+1) g Λ ≤ cutValue (n+1) h Λ) :
    ∃ j : Fin (n+1), Active (n+1) h Λ (fun _ => false) ∧
      Active (n+1) h Λ (singletonMask j) := by
  classical
  let F : Finset (Fin (n+1) → Bool) :=
    Finset.univ.filter (fun mask => Active (n+1) h Λ mask ∧ MaskNonempty mask)
  obtain ⟨s,hs,hNs⟩ := maximizer_nonempty_active n h Λ hh hΛ hmax
  have hF : F.Nonempty := ⟨s,by simp [F,hs,hNs]⟩
  have hA : ∀ mask ∈ F, Active (n+1) h Λ mask := by
    intro mask hm
    exact (Finset.mem_filter.mp hm).2.1
  have hN : ∀ mask ∈ F, MaskNonempty mask := by
    intro mask hm
    exact (Finset.mem_filter.mp hm).2.2
  obtain ⟨hI,⟨j,hj⟩⟩ := active_common_intersection (n+1) h Λ hh hΛ F hF hA hN
  have hunique : ∀ k, commonMask F k=true → k=j := by
    intro k hk
    by_contra hkj
    apply maximizer_no_two_common (n+1) h Λ hh hΛ hmax k j hkj (hI.1 k hk) (hI.1 j hj)
    intro mask ha hn
    have hm : mask ∈ F := by simp [F,ha,hn]
    exact ⟨(commonMask_selected F k).mp hk mask hm,(commonMask_selected F j).mp hj mask hm⟩
  have heq : commonMask F=singletonMask j := by
    funext k
    apply Bool.eq_iff_iff.mpr
    simp only [singletonMask,decide_eq_true_eq]
    exact ⟨hunique k,fun hkj => hkj ▸ hj⟩
  exact ⟨j,maximizer_empty_active (n+1) h Λ hh hΛ hmax,heq ▸ hI⟩

/-- The capacity has a maximizing schedule at which both the empty and a
singleton cut attain its value. -/
theorem capacity_principal (n : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    ∃ (h : Fin (n+1) → ℝ) (j : Fin (n+1)), (∀ k, 0 ≤ h k) ∧
      capacity (n+1) Λ=cutValue (n+1) h Λ ∧
      Active (n+1) h Λ (fun _ => false) ∧ Active (n+1) h Λ (singletonMask j) := by
  obtain ⟨h,hh,heq⟩ := capacity_attained (n+1) Λ hΛ
  have hmax : ∀ g : Fin (n+1) → ℝ, (∀ k, 0 ≤ g k) → cutValue (n+1) g Λ ≤ cutValue (n+1) h Λ := by
    intro g hg
    rw [← heq]
    exact le_iSup (fun g : {g : Fin (n+1) → ℝ // ∀ k, 0 ≤ g k} => cutValue (n+1) g.val Λ) ⟨g,hg⟩
  obtain ⟨j,hE,hS⟩ := maximizer_principal n h Λ hh hΛ hmax
  exact ⟨h,j,hh,heq,hE,hS⟩

end
end SilverAudit.Capacity
