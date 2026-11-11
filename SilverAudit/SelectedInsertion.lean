-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.PaddedCutPartition

namespace SilverAudit.Capacity
noncomputable section
set_option maxHeartbeats 1800000

theorem selectedSteps_mem_iff (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (x : ℝ) :
    x ∈ selectedSteps n h mask ↔ ∃ i : Fin n, mask i=true ∧ h i=x := by
  induction n with
  | zero => simp [selectedSteps]
  | succ n ih =>
    rw [selectedSteps]
    by_cases hm : mask 0=true
    · rw [if_pos hm,List.mem_cons,ih]
      constructor
      · rintro (he | ⟨i,hi,he⟩)
        · exact ⟨0,hm,he.symm⟩
        · exact ⟨i.succ,hi,he⟩
      · rintro ⟨i,hi,he⟩
        induction i using Fin.cases with
        | zero => exact Or.inl he.symm
        | succ i => exact Or.inr ⟨i,hi,he⟩
    · rw [if_neg hm,ih]
      constructor
      · rintro ⟨i,hi,he⟩
        exact ⟨i.succ,hi,he⟩
      · rintro ⟨i,hi,he⟩
        induction i using Fin.cases with
        | zero => exact False.elim (hm hi)
        | succ i => exact ⟨i,hi,he⟩

/-- The selected product acquires precisely the inserted checkpoint factor,
regardless of its chronological position. -/
theorem selectedSteps_prod_insert {A : Type*} [CommMonoid A] (f : ℝ → A)
    (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (j : Fin n) (hj : mask j=false) :
    ((selectedSteps n h (Function.update mask j true)).map f).prod=
      f (h j)*((selectedSteps n h mask).map f).prod := by
  rw [selectedSteps_prod_map,selectedSteps_prod_map]
  let g : Fin n → A := fun i => if mask i then f (h i) else 1
  have hg : g j=1 := by simp [g,hj]
  have hf : (fun i : Fin n => if Function.update mask j true i then f (h i) else 1)=
      Function.update g j (f (h j)) := by
    funext i
    by_cases hi : i=j
    · subst i
      simp
    · simp [Function.update_apply,hi,g]
  rw [hf,Finset.prod_update_of_mem (Finset.mem_univ j)]
  have hself := Finset.prod_update_of_mem (Finset.mem_univ j) g (g j)
  rw [Function.update_eq_self,hg,one_mul] at hself
  rw [← hself]

end
end SilverAudit.Capacity
