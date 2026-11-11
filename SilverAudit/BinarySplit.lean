-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CheckpointSplit
import SilverAudit.PhiInverseError

namespace SilverAudit.Capacity
noncomputable section
set_option maxHeartbeats 1600000

theorem realCutCost_empty (n : ℕ) (h : Fin n → ℝ) (acc Λ : ℝ) :
    realCutCost n h (fun _ => false) acc Λ=ArcCost.phi (acc+(List.ofFn h).sum+Λ) := by
  induction n generalizing acc with
  | zero => simp [realCutCost]
  | succ n ih =>
    rw [realCutCost,if_neg Bool.false_ne_true,ih,List.ofFn_succ,List.sum_cons]
    congr 1
    ring

theorem eligible_empty (n : ℕ) (h : Fin n → ℝ) : Eligible n h (fun _ => false) := by
  intro i hi
  exact False.elim (Bool.false_ne_true hi)

/-- When a singleton is active, both of its empty subcuts already minimize
the actual restricted cut problems. -/
theorem principal_subproblems (n : ℕ) (h : Fin n → ℝ) (j : Fin n) (Λ : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hΛ : 0 ≤ Λ) (hS : Active n h Λ (singletonMask j))
    (S : CheckpointSplit h j) :
    minimumValue S.leftSize S.left 0=ArcCost.phi (List.ofFn S.left).sum ∧
      minimumValue S.rightSize S.right Λ=ArcCost.phi ((List.ofFn S.right).sum+Λ) := by
  have hq : 0 < h j-2 := sub_pos.mpr (hS.1 j (by simp [singletonMask]))
  have hl := S.left_nonneg hh
  have hr := S.right_nonneg hh
  have hls : 0 ≤ (List.ofFn S.left).sum := List.sum_nonneg (by simpa using hl)
  have hrs : 0 ≤ (List.ofFn S.right).sum+Λ := add_nonneg (List.sum_nonneg (by simpa using hr)) hΛ
  have hx := ArcCost.phi_positive _ hls
  have hy := ArcCost.phi_positive _ hrs
  have hJS := S.factor (fun _ => false) (fun _ => false) 0 Λ
  rw [S.singleton,hS.2,realCutCost_empty,realCutCost_empty,zero_add,zero_add,add_zero] at hJS
  have hJprod := (eq_div_iff hq.ne').mp hJS
  obtain ⟨s,hs⟩ := active_exists S.leftSize S.left 0 hl le_rfl
  obtain ⟨t,ht⟩ := active_exists S.rightSize S.right Λ hr hΛ
  have hleft := minimumValue_le_cost n h (S.lift s (fun _ => false)) Λ hh hΛ
    (S.eligible s (fun _ => false) (by linarith) hs.1 (eligible_empty _ _))
  rw [S.factor,realCutCost_empty,zero_add,hs.2] at hleft
  have hlprod := (le_div_iff₀ hq).mp hleft
  have hright := minimumValue_le_cost n h (S.lift (fun _ => false) t) Λ hh hΛ
    (S.eligible (fun _ => false) t (by linarith) (eligible_empty _ _) ht.1)
  rw [S.factor,realCutCost_empty,zero_add,add_zero,ht.2] at hright
  have hrprod := (le_div_iff₀ hq).mp hright
  have hlupper := minimumValue_le_cost S.leftSize S.left (fun _ => false) 0 hl le_rfl (eligible_empty _ _)
  have hrupper := minimumValue_le_cost S.rightSize S.right (fun _ => false) Λ hr hΛ (eligible_empty _ _)
  rw [realCutCost_empty,zero_add,add_zero] at hlupper
  rw [realCutCost_empty,zero_add] at hrupper
  constructor <;> apply le_antisymm
  · exact hlupper
  · nlinarith
  · exact hrupper
  · nlinarith

/-- The binary inverse identity follows from the two actual active costs. -/
theorem principal_inverse_identity (n : ℕ) (h : Fin n → ℝ) (j : Fin n) (Λ : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hΛ : 0 ≤ Λ)
    (hE : Active n h Λ (fun _ => false)) (hS : Active n h Λ (singletonMask j))
    (S : CheckpointSplit h j) :
    ArcCost.inversePhi (minimumValue n h Λ)=
      ArcCost.inversePhi (minimumValue S.leftSize S.left 0)+
      ArcCost.inversePhi (minimumValue S.rightSize S.right Λ)+2+
      minimumValue S.leftSize S.left 0*minimumValue S.rightSize S.right Λ/minimumValue n h Λ := by
  have hq : 0 < h j-2 := sub_pos.mpr (hS.1 j (by simp [singletonMask]))
  have hl := S.left_nonneg hh
  have hr := S.right_nonneg hh
  have hls : 0 ≤ (List.ofFn S.left).sum := List.sum_nonneg (by simpa using hl)
  have hrs : 0 ≤ (List.ofFn S.right).sum+Λ := add_nonneg (List.sum_nonneg (by simpa using hr)) hΛ
  have hsum : 0 ≤ (List.ofFn h).sum+Λ := add_nonneg (List.sum_nonneg (by simpa using hh)) hΛ
  obtain ⟨hL,hR⟩ := principal_subproblems n h j Λ hh hΛ hS S
  have hEeq := hE.2
  rw [realCutCost_empty,zero_add] at hEeq
  have hSeq := S.factor (fun _ => false) (fun _ => false) 0 Λ
  rw [S.singleton,hS.2,realCutCost_empty,realCutCost_empty,zero_add,zero_add,add_zero] at hSeq
  have hJprod := (eq_div_iff hq.ne').mp hSeq
  have hJpos := minimumValue_positive n h Λ
  rw [hL,hR,← hEeq,ArcCost.inversePhi_phi _ hsum,
    ArcCost.inversePhi_phi _ hls,ArcCost.inversePhi_phi _ hrs]
  have hquot : ArcCost.phi (List.ofFn S.left).sum*ArcCost.phi ((List.ofFn S.right).sum+Λ)/
      ArcCost.phi ((List.ofFn h).sum+Λ)=h j-2 := by
    apply (div_eq_iff (ArcCost.phi_positive _ hsum).ne').mpr
    rw [hEeq]
    nlinarith
  rw [hquot,S.mass]
  ring

end
end SilverAudit.Capacity
