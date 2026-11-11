-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CartesianTree

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 2400000

/-- The complete signed interval retained below a chronological subtree. -/
def ScheduleTree.nodeValues : ScheduleTree → List ℝ
  | .leaf _ => []
  | .node left q right => left.nodeValues++q::right.nodeValues

theorem ScheduleTree.nodeValues_positive (T : ScheduleTree) (hT : T.Cartesian) :
    ∀ q ∈ T.nodeValues,0 < q := by
  induction T with
  | leaf xs => simp [nodeValues]
  | node left q right ihL ihR =>
    obtain ⟨hL,hR,hq,hl,hr⟩ := hT
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact ihL hL v hv
    · rcases List.mem_cons.mp hv with hv | hv
      · simpa only [hv] using hq
      · exact ihR hR v hv

theorem ScheduleTree.nodeValues_eq_positive (T : ScheduleTree) (hT : T.Cartesian) :
    T.nodeValues=T.schedule.filter (fun q => 0 < q) := by
  induction T with
  | leaf xs =>
    change []=xs.filter (fun q => 0 < q)
    symm
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simpa only [decide_eq_true_eq] using not_lt_of_ge (hT x hx)
  | node left q right ihL ihR =>
    obtain ⟨hL,hR,hq,hl,hr⟩ := hT
    simp only [nodeValues,schedule,List.filter_append,List.filter_cons,decide_eq_true_eq,hq,if_true,ihL hL,ihR hR]

theorem ScheduleTree.left_below_pivot (left right : ScheduleTree) (q : ℝ)
    (hT : (ScheduleTree.node left q right).Cartesian) : ∀ x ∈ left.schedule,x < q := hT.2.2.2.1

theorem ScheduleTree.right_below_pivot (left right : ScheduleTree) (q : ℝ)
    (hT : (ScheduleTree.node left q right).Cartesian) : ∀ x ∈ right.schedule,x ≤ q := hT.2.2.2.2

/-- All positive vertices of a subtree have priority at most its parent pivot;
equality can occur only in the right chronological child. -/
theorem ScheduleTree.children_threshold_empty (left right : ScheduleTree) (q θ : ℝ)
    (hT : (ScheduleTree.node left q right).Cartesian) (hqθ : q ≤ θ) :
    (left.nodeValues.filter (fun x => θ < x))=[] ∧
      (right.nodeValues.filter (fun x => θ < x))=[] := by
  have hL := hT.1
  have hR := hT.2.1
  rw [left.nodeValues_eq_positive hL,right.nodeValues_eq_positive hR]
  constructor
  · apply List.filter_eq_nil_iff.mpr
    intro x hx
    have hmem := (List.mem_filter.mp hx).1
    simpa only [decide_eq_true_eq] using not_lt_of_ge ((hT.2.2.2.1 x hmem).le.trans hqθ)
  · apply List.filter_eq_nil_iff.mpr
    intro x hx
    have hmem := (List.mem_filter.mp hx).1
    simpa only [decide_eq_true_eq] using not_lt_of_ge ((hT.2.2.2.2 x hmem).trans hqθ)

/-- Actual gap lists of the threshold pruning, retaining the whole unselected
subtree as one chronological interval. -/
def ScheduleTree.thresholdGaps : ScheduleTree → ℝ → List (List ℝ)
  | .leaf xs,_ => [xs]
  | .node left q right,θ => if θ < q then left.thresholdGaps θ++right.thresholdGaps θ else
      [left.schedule++q::right.schedule]

theorem ScheduleTree.thresholdGaps_nonempty (T : ScheduleTree) (θ : ℝ) : T.thresholdGaps θ ≠ [] := by
  induction T with
  | leaf xs => simp [thresholdGaps]
  | node left q right ihL ihR =>
    unfold thresholdGaps
    split_ifs
    · exact List.append_ne_nil_of_right_ne_nil _ ihR
    · simp

end
end SilverAudit.Bands
