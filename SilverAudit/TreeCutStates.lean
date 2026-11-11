-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CartesianWindowWeights

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 3000000

def markedPivots : List (ℝ × Bool) → ℝ → List ℝ
  | [],_ => []
  | (q,b)::rest,B => if b then (q-B)::markedPivots rest B else markedPivots rest B

theorem markedPivots_append (xs ys : List (ℝ × Bool)) (B : ℝ) :
    markedPivots (xs++ys) B=markedPivots xs B++markedPivots ys B := by
  induction xs with
  | nil => rfl
  | cons step xs ih =>
    obtain ⟨q,b⟩ := step
    cases b <;> simp only [List.cons_append,markedPivots,if_true,Bool.false_eq_true,if_false,ih]

theorem markedPivots_unselected (xs : List ℝ) (B : ℝ) : markedPivots (markSteps xs false) B=[] := by
  induction xs with
  | nil => rfl
  | cons q xs ih => exact ih

theorem markedPivots_ofFn (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (B : ℝ) :
    markedPivots (List.ofFn (fun i => (h i,mask i))) B=cutPivots n h mask B := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ]
    unfold cutPivots
    rw [markedPivots,selectedSteps]
    split_ifs
    · rw [List.map_cons]
      exact congrArg (List.cons (h 0-B)) (ih _ _)
    · exact ih _ _

def ScheduleTree.cutLogState (T : ScheduleTree) (keep : List Bool → Bool) (path : List Bool) (B Λ : ℝ) : ℝ :=
  match T with
  | .leaf xs => Real.log (prefixMax xs+B+Λ)
  | .node left q right => if keep path then
      left.cutLogState keep (path++[false]) B 0+right.cutLogState keep (path++[true]) B Λ-Real.log (q-B)
    else Real.log (prefixMax T.schedule+B+Λ)

def ScheduleTree.cutPotentialState (T : ScheduleTree) (keep : List Bool → Bool) (path : List Bool) (B Λ : ℝ) : ℝ :=
  match T with
  | .leaf xs => (prefixMax xs+B+Λ)^Silver.nu
  | .node left q right => if keep path then
      left.cutPotentialState keep (path++[false]) B 0+right.cutPotentialState keep (path++[true]) B Λ
    else (prefixMax T.schedule+B+Λ)^Silver.nu

theorem massPotential_append (xs ys : List ℝ) : massPotential (xs++ys)=massPotential xs+massPotential ys := by
  simp only [massPotential,List.map_append,List.sum_append]

theorem paddedGapMasses_zero (gaps : List (List ℝ)) (B : ℝ) :
    paddedGapMasses gaps B 0=gaps.map (fun gap => prefixMax gap+B) := by
  induction gaps with
  | nil => rfl
  | cons gap rest ih =>
    have hzero : terminalPadding rest 0=0 := by unfold terminalPadding; split_ifs <;> rfl
    rw [paddedGapMasses_head,hzero,add_zero,ih]
    rfl

theorem ScheduleTree.pruningGaps_nonempty (T : ScheduleTree) (keep : List Bool → Bool) (path : List Bool) :
    T.pruningGaps keep path ≠ [] := by
  induction T generalizing path with
  | leaf xs => simp [pruningGaps]
  | node left q right ihL ihR =>
    rw [pruningGaps]
    split_ifs
    · exact List.append_ne_nil_of_right_ne_nil _ (ihR _)
    · simp

/-- The recursive tree potential is the literal chronological gap power sum. -/
theorem ScheduleTree.cutPotentialState_eq (T : ScheduleTree) (keep : List Bool → Bool) (path : List Bool) (B Λ : ℝ) :
    T.cutPotentialState keep path B Λ=massPotential (paddedGapMasses (T.pruningGaps keep path) B Λ) := by
  induction T generalizing path Λ with
  | leaf xs => simp [cutPotentialState,pruningGaps,paddedGapMasses,massPotential]
  | node left q right ihL ihR =>
    by_cases hroot : keep path=true
    · rw [cutPotentialState,if_pos hroot,pruningGaps,if_pos hroot,
        paddedGapMasses_append _ _ B Λ (right.pruningGaps_nonempty keep (path++[true])),
        ← paddedGapMasses_zero,massPotential_append,← ihL,← ihR]
    · rw [cutPotentialState,if_neg hroot,pruningGaps,if_neg hroot]
      simp [paddedGapMasses,massPotential]

end
end SilverAudit.Bands
