-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CartesianTreeCuts

namespace SilverAudit.Bands
open Capacity
noncomputable section
set_option maxHeartbeats 2400000

def markedGapLists : List (ℝ × Bool) → List ℝ → List (List ℝ)
  | [],acc => [acc]
  | (q,b)::rest,acc => if b then acc::markedGapLists rest [] else markedGapLists rest (acc++[q])

theorem markedGapLists_ofFn (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (acc : List ℝ) :
    markedGapLists (List.ofFn (fun i => (h i,mask i))) acc=cutGapLists n h mask acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,markedGapLists,cutGapLists]
    split_ifs
    · exact congrArg (fun gaps => acc::gaps) (ih _ _ [])
    · exact ih _ _ (acc++[h 0])

theorem markedGapLists_unselected (xs acc : List ℝ) :
    markedGapLists (markSteps xs false) acc=[acc++xs] := by
  induction xs generalizing acc with
  | nil => simp [markSteps,markedGapLists]
  | cons x xs ih =>
    change markedGapLists (markSteps xs false) (acc++[x])=_
    rw [ih]
    simp only [List.append_assoc,List.singleton_append]

theorem markedGapLists_append_selected (left right : List (ℝ × Bool)) (q : ℝ) (acc : List ℝ) :
    markedGapLists (left++(q,true)::right) acc=markedGapLists left acc++markedGapLists right [] := by
  induction left generalizing acc with
  | nil => simp [markedGapLists]
  | cons step left ih =>
    obtain ⟨x,b⟩ := step
    cases b
    · simpa only [List.cons_append,markedGapLists,Bool.false_eq_true,if_false] using ih (acc++[x])
    · simp only [List.cons_append,markedGapLists,if_true]
      rw [ih]

def thresholdMark (xs : List ℝ) (θ : ℝ) : List (ℝ × Bool) :=
  xs.map (fun q => (q,decide (θ<q)))

theorem thresholdMark_unselected (xs : List ℝ) (θ : ℝ) (hx : ∀ q ∈ xs,q ≤ θ) :
    thresholdMark xs θ=markSteps xs false := by
  unfold thresholdMark markSteps
  apply List.map_congr_left
  intro q hq
  simp only [not_lt_of_ge (hx q hq),decide_false]

/-- The literal chronological gap list of the actual threshold pruning. -/
theorem ScheduleTree.thresholdGaps_eq_marked (T : ScheduleTree) (hT : T.Cartesian)
    (θ : ℝ) (hθ : 0 ≤ θ) : T.thresholdGaps θ=markedGapLists (thresholdMark T.schedule θ) [] := by
  induction T with
  | leaf xs =>
    rw [show (ScheduleTree.leaf xs).schedule=xs from rfl,
      thresholdMark_unselected xs θ (fun q hq => (hT q hq).trans hθ),markedGapLists_unselected]
    rfl
  | node left q right ihL ihR =>
    by_cases hq : θ<q
    · rw [ScheduleTree.thresholdGaps,if_pos hq]
      rw [ihL hT.1,ihR hT.2.1]
      simp only [ScheduleTree.schedule,thresholdMark,List.map_append,List.map_cons,decide_eq_true hq]
      rw [markedGapLists_append_selected]
    · have hqθ : q ≤ θ := le_of_not_gt hq
      have hall : ∀ v ∈ (ScheduleTree.node left q right).schedule,v ≤ θ := by
        intro v hv
        rcases List.mem_append.mp hv with hv | hv
        · exact (hT.2.2.2.1 v hv).le.trans hqθ
        · rcases List.mem_cons.mp hv with hv | hv
          · simpa only [hv] using hqθ
          · exact (hT.2.2.2.2 v hv).trans hqθ
      rw [thresholdMark_unselected _ θ hall,markedGapLists_unselected]
      simp only [ScheduleTree.thresholdGaps,hq,if_false,List.nil_append,ScheduleTree.schedule]

/-- Equality with the same finite Boolean cuts used by every earlier budget. -/
theorem cartesianTree_threshold_cut (xs : List ℝ) (θ : ℝ) (hθ : 0 ≤ θ) :
    (cartesianTree xs).thresholdGaps θ=
      cutGapLists xs.length (fun i => xs[i.val]) (fun i => decide (θ<xs[i.val])) [] := by
  rw [(cartesianTree xs).thresholdGaps_eq_marked (cartesianTree_valid xs) θ hθ,cartesianTree_schedule]
  have hmark : thresholdMark xs θ=List.ofFn (fun i : Fin xs.length => (xs[i.val],decide (θ<xs[i.val]))) := by
    unfold thresholdMark
    have hh := congrArg (List.map (fun q : ℝ => (q,decide (θ<q)))) (List.ofFn_getElem (xs := xs))
    simpa only [List.map_ofFn,Function.comp_def] using hh.symm
  rw [hmark,markedGapLists_ofFn]

end
end SilverAudit.Bands
