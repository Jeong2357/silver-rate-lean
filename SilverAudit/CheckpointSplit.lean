-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.MaximizerPrincipal

namespace SilverAudit.Capacity
noncomputable section
set_option maxHeartbeats 1600000

/-- A constructive split of the actual chronological cost at a checkpoint.
The lift selects that checkpoint and arbitrary cuts in its two subintervals. -/
structure CheckpointSplit {n : ℕ} (h : Fin n → ℝ) (j : Fin n) where
  leftSize : ℕ
  rightSize : ℕ
  left : Fin leftSize → ℝ
  right : Fin rightSize → ℝ
  sizes : leftSize+rightSize+1=n
  mass : (List.ofFn h).sum=(List.ofFn left).sum+h j+(List.ofFn right).sum
  left_nonneg : (∀ i, 0 ≤ h i) → ∀ i, 0 ≤ left i
  right_nonneg : (∀ i, 0 ≤ h i) → ∀ i, 0 ≤ right i
  lift : (Fin leftSize → Bool) → (Fin rightSize → Bool) → (Fin n → Bool)
  singleton : lift (fun _ => false) (fun _ => false)=singletonMask j
  eligible : ∀ s t, 2 < h j → Eligible leftSize left s → Eligible rightSize right t → Eligible n h (lift s t)
  factor : ∀ s t acc Λ, realCutCost n h (lift s t) acc Λ=
    realCutCost leftSize left s acc 0*realCutCost rightSize right t 0 Λ/(h j-2)

/-- Every actual schedule admits the split, with no cost or recurrence supplied
as an assumption. -/
def checkpointSplit (n : ℕ) (h : Fin n → ℝ) (j : Fin n) : CheckpointSplit h j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    induction j using Fin.cases with
    | zero =>
      refine ⟨0,n,(fun i => Fin.elim0 i),(fun i => h i.succ),by omega,?_,?_,?_,
        (fun _ t => Fin.cons true t),?_,?_,?_⟩
      · simp [List.ofFn_succ]
      · intro _ i
        exact Fin.elim0 i
      · intro hh i
        exact hh i.succ
      · funext i
        induction i using Fin.cases with
        | zero => simp [singletonMask]
        | succ i => simp [singletonMask,Fin.succ_ne_zero]
      · intro s t hj hs ht
        exact (eligible_succ n h (Fin.cons true t)).mpr ⟨fun _ => hj,ht⟩
      · intro s t acc Λ
        simp only [realCutCost,Fin.cons_zero,Fin.cons_succ,if_true,add_zero]
        ring
    | succ j =>
      let S := ih (fun i => h i.succ) j
      refine ⟨S.leftSize+1,S.rightSize,Fin.cons (h 0) S.left,S.right,by have := S.sizes; omega,
        ?_,?_,?_,(fun s t => Fin.cons (s 0) (S.lift (fun i => s i.succ) t)),?_,?_,?_⟩
      · rw [List.ofFn_succ,List.sum_cons,List.ofFn_succ,List.sum_cons]
        simp only [Fin.cons_zero,Fin.cons_succ]
        have hm := S.mass
        linarith
      · intro hh i
        induction i using Fin.cases with
        | zero => exact hh 0
        | succ i => exact S.left_nonneg (fun k => hh k.succ) i
      · intro hh
        exact S.right_nonneg (fun k => hh k.succ)
      · change Fin.cons false (S.lift (fun _ => false) (fun _ => false))=singletonMask j.succ
        rw [S.singleton]
        funext i
        induction i using Fin.cases with
        | zero => simp [singletonMask,(Fin.succ_ne_zero j).symm]
        | succ i => simp [singletonMask]
      · intro s t hj hs ht
        obtain ⟨hs0,hst⟩ := (eligible_succ S.leftSize (Fin.cons (h 0) S.left) s).mp hs
        exact (eligible_succ n h _).mpr ⟨hs0,S.eligible _ t hj hst ht⟩
      · intro s t acc Λ
        simp only [realCutCost,Fin.cons_zero,Fin.cons_succ]
        split_ifs with hs
        · rw [S.factor]
          ring
        · rw [S.factor]

end
end SilverAudit.Capacity
