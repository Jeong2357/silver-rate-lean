-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CutPlanScoreBound

namespace SilverAudit.Tiles
open Bands SignedIntervals
noncomputable section
set_option maxHeartbeats 6200000

def pairScore (T : ScheduleTree) (u Λ C cstar : ℝ) (I J : CutBlock) : ℝ :=
  completeScore T I.gap (tileDepth u) Λ cstar-
    8*drawdown (T.descend I.gap).schedule/T.vertexValue I.pivot-fallbackPenalty T J.gap u Λ C

structure LocalPair (T : ScheduleTree) (u Λ C cstar : ℝ) (I J : CutBlock) : Prop where
  complete : CompleteResult T I.gap J.gap I.pivot u Λ cstar
  shallow : ShallowExtension T J.gap (T.vertexValue J.pivot) u Λ C

def pairedPositiveScore (keep : CutBlock → CutBlock → Prop) (score : CutBlock → CutBlock → ℝ) :
    List CutBlock → ℝ
  | [] => 0
  | [_] => 0
  | I::J::rest => by
      classical
      exact (if keep I J then max (score I J) 0 else 0)+pairedPositiveScore keep score rest

/-- Positive eligible pairs at one parity are disjoint. They admit an
exact chronological decomposition into an initial ordinary prefix and
the selected pairs with their intervening ordinary blocks. -/
theorem paired_plan_exists (T : ScheduleTree) (u Λ C cstar : ℝ)
    (keep : CutBlock → CutBlock → Prop) (Is : List CutBlock)
    (helig : ∀ I ∈ Is,2<T.vertexValue I.pivot)
    (hlocal : ∀ I ∈ Is,∀ J ∈ Is,keep I J → LocalPair T u Λ C cstar I J) :
    ∃ front : List CutBlock,∃ pairs : List (PlannedPair T u Λ C cstar),
      front++pairs.flatMap PlannedPair.blocks=Is ∧
      (∀ I ∈ front,2<T.vertexValue I.pivot) ∧
      (pairs.map PlannedPair.score).sum=pairedPositiveScore keep (pairScore T u Λ C cstar) Is := by
  classical
  revert helig hlocal
  induction Is using List.twoStepInduction with
  | nil => intro helig hlocal; exact ⟨[],[],rfl,by simp,rfl⟩
  | singleton I => intro helig hlocal; exact ⟨[I],[],rfl,helig,rfl⟩
  | cons_cons I J Is ih ihOne =>
    intro helig hlocal
    have htail : ∀ K ∈ Is,2<T.vertexValue K.pivot := fun K hK => helig K (by simp only [List.mem_cons]; tauto)
    have htailLocal : ∀ K ∈ Is,∀ L ∈ Is,keep K L → LocalPair T u Λ C cstar K L := by
      intro K hK L hL hk
      exact hlocal K (by simp only [List.mem_cons]; tauto) L (by simp only [List.mem_cons]; tauto) hk
    obtain ⟨front,pairs,hplan,hfront,hscore⟩ := ih htail htailLocal
    by_cases hsel : keep I J ∧ 0<pairScore T u Λ C cstar I J
    · have hl := hlocal I (by simp) J (by simp) hsel.1
      let P : PlannedPair T u Λ C cstar := {
        first := I
        second := J
        ordinary := front
        complete := hl.complete
        shallow := hl.shallow
        first_above := helig I (by simp)
        second_above := helig J (by simp)
        ordinary_above := hfront
      }
      refine ⟨[],P::pairs,?_,by simp,?_⟩
      · simp only [List.nil_append,List.flatMap_cons,P,PlannedPair.blocks,List.cons_append]
        rw [hplan]
      · simp only [List.map_cons,List.sum_cons,pairedPositiveScore,if_pos hsel.1,max_eq_left hsel.2.le,hscore]
        rfl
    · refine ⟨I::J::front,pairs,?_,?_,?_⟩
      · simp only [List.cons_append,hplan]
      · intro K hK
        rcases List.mem_cons.mp hK with rfl | hK
        · exact helig K (by simp)
        rcases List.mem_cons.mp hK with rfl | hK
        · exact helig K (by simp)
        · exact hfront K hK
      · rw [hscore,pairedPositiveScore]
        by_cases hk : keep I J
        · have hs : pairScore T u Λ C cstar I J ≤ 0 := le_of_not_gt (fun hs => hsel ⟨hk,hs⟩)
          rw [if_pos hk,max_eq_right hs,zero_add]
        · rw [if_neg hk,zero_add]

def parityPositiveScore (keep : CutBlock → CutBlock → Prop) (score : CutBlock → CutBlock → ℝ)
    (Is : List CutBlock) (odd : Bool) : ℝ :=
  pairedPositiveScore keep score (if odd then Is.tail else Is)

theorem parity_plan_exists (T : ScheduleTree) (u Λ C cstar : ℝ)
    (keep : CutBlock → CutBlock → Prop) (Is : List CutBlock) (odd : Bool)
    (helig : ∀ I ∈ Is,2<T.vertexValue I.pivot)
    (hlocal : ∀ I ∈ Is,∀ J ∈ Is,keep I J → LocalPair T u Λ C cstar I J) :
    ∃ front : List CutBlock,∃ pairs : List (PlannedPair T u Λ C cstar),
      front++pairs.flatMap PlannedPair.blocks=Is ∧
      (∀ I ∈ front,2<T.vertexValue I.pivot) ∧
      (pairs.map PlannedPair.score).sum=parityPositiveScore keep (pairScore T u Λ C cstar) Is odd := by
  cases odd with
  | false => exact paired_plan_exists T u Λ C cstar keep Is helig hlocal
  | true =>
    cases Is with
    | nil => exact ⟨[],[],rfl,by simp,rfl⟩
    | cons I Is =>
      have he : ∀ K ∈ Is,2<T.vertexValue K.pivot := fun K hK => helig K (List.mem_cons_of_mem _ hK)
      have hl : ∀ K ∈ Is,∀ L ∈ Is,keep K L → LocalPair T u Λ C cstar K L :=
        fun K hK L hL hk => hlocal K (List.mem_cons_of_mem _ hK) L (List.mem_cons_of_mem _ hL) hk
      obtain ⟨front,pairs,hplan,hfront,hscore⟩ := paired_plan_exists T u Λ C cstar keep Is he hl
      refine ⟨I::front,pairs,?_,?_,hscore⟩
      · simp only [List.cons_append,hplan]
      · intro K hK
        rcases List.mem_cons.mp hK with rfl | hK
        · exact helig K (List.mem_cons_self)
        · exact hfront K hK

end
end SilverAudit.Tiles
