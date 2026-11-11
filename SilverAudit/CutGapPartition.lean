-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RankAbelBound

namespace SilverAudit.Capacity
noncomputable section
set_option maxHeartbeats 1800000

/-- The literal chronological gap lists of an actual selected Boolean cut. -/
def cutGapLists : (n : ℕ) → (Fin n → ℝ) → (Fin n → Bool) → List ℝ → List (List ℝ)
  | 0,_,_,acc => [acc]
  | n+1,h,mask,acc => if mask 0 then
      acc::cutGapLists n (fun i => h i.succ) (fun i => mask i.succ) []
    else cutGapLists n (fun i => h i.succ) (fun i => mask i.succ) (acc++[h 0])

theorem cutGapLists_nonempty (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (acc : List ℝ) :
    cutGapLists n h mask acc ≠ [] := by
  induction n generalizing acc with
  | zero => simp [cutGapLists]
  | succ n ih =>
    rw [cutGapLists]
    split_ifs
    · simp
    · exact ih _ _ _

/-- The first unselected interval is independent of the initial prefix.
Only the first gap absorbs that prefix. -/
structure FirstGapView {n : ℕ} (h : Fin n → ℝ) (mask : Fin n → Bool) where
  first : List ℝ
  rest : List (List ℝ)
  equality : ∀ acc : List ℝ, cutGapLists n h mask acc=(acc++first)::rest

def firstGapView (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) : FirstGapView h mask := by
  induction n with
  | zero => exact ⟨[],[],by intro acc; simp [cutGapLists]⟩
  | succ n ih =>
    by_cases hm : mask 0=true
    · exact ⟨[],cutGapLists n (fun i => h i.succ) (fun i => mask i.succ) [],by intro acc; simp [cutGapLists,hm]⟩
    · let S := ih (fun i => h i.succ) (fun i => mask i.succ)
      refine ⟨h 0::S.first,S.rest,?_⟩
      intro acc
      rw [cutGapLists,if_neg hm,S.equality]
      simp [List.append_assoc]

theorem update_bool_tail_zero (n : ℕ) (mask : Fin (n+1) → Bool) :
    (fun i : Fin n => Function.update mask 0 true i.succ)=(fun i => mask i.succ) := by
  funext i
  simp [Function.update_apply]

theorem update_bool_head_succ (n : ℕ) (mask : Fin (n+1) → Bool) (i : Fin n) :
    Function.update mask i.succ true 0=mask 0 := by
  simp [Function.update_apply,(Fin.succ_ne_zero i).symm]

theorem update_bool_tail_succ (n : ℕ) (mask : Fin (n+1) → Bool) (i : Fin n) :
    (fun j : Fin n => Function.update mask i.succ true j.succ)=
      Function.update (fun j => mask j.succ) i true := by
  funext j
  simp [Function.update_apply]

/-- Inserting any previously unselected checkpoint literally replaces one
actual gap by its two actual child intervals. -/
theorem cutGapLists_insert (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (j : Fin n)
    (hj : mask j=false) (acc : List ℝ) :
    ∃ (before after : List (List ℝ)) (left right : List ℝ),
      cutGapLists n h mask acc=before++(left++h j::right)::after ∧
      cutGapLists n h (Function.update mask j true) acc=before++left::right::after := by
  induction n generalizing acc with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    induction j using Fin.cases with
    | zero =>
      let S := firstGapView n (fun i => h i.succ) (fun i => mask i.succ)
      refine ⟨[],S.rest,acc,S.first,?_,?_⟩
      · rw [cutGapLists]
        simp only [hj,Bool.false_eq_true,if_false]
        rw [S.equality]
        simp [List.append_assoc]
      · rw [cutGapLists]
        simp only [Function.update_self,if_true,update_bool_tail_zero]
        rw [S.equality]
        simp
    | succ j =>
      by_cases hm : mask 0=true
      · obtain ⟨before,after,left,right,hOld,hNew⟩ := ih (fun i => h i.succ) (fun i => mask i.succ) j hj []
        refine ⟨acc::before,after,left,right,?_,?_⟩
        · simp only [cutGapLists,hm,if_true,hOld,List.cons_append]
        · rw [cutGapLists,update_bool_head_succ,if_pos hm,update_bool_tail_succ,hNew]
          rfl
      · obtain ⟨before,after,left,right,hOld,hNew⟩ := ih (fun i => h i.succ) (fun i => mask i.succ) j hj (acc++[h 0])
        refine ⟨before,after,left,right,?_,?_⟩
        · simpa only [cutGapLists,hm,Bool.false_eq_true,if_false] using hOld
        · rw [cutGapLists,update_bool_head_succ,if_neg hm,update_bool_tail_succ]
          exact hNew

end
end SilverAudit.Capacity
