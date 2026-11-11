-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.FiniteForestBellman

namespace SilverAudit.Transport
open Bands
noncomputable section
set_option maxHeartbeats 5200000

theorem actualValue_zero_of_not_mem (T : ScheduleTree) (U : Finset (List Bool))
    (B Λ penalty : ℝ) (v : List Bool) (hv : v ∉ U) :
    actualValue T U B Λ penalty v=0 := by
  unfold actualValue
  cases T.descend v with
  | leaf xs => rfl
  | node left q right => simp only [bellmanValue,if_neg hv]

theorem forest_children_value (U : Finset (List Bool)) (value : List Bool → ℝ)
    (hz : ∀ v,v ∉ U → value v=0) (p : List Bool) :
    (∑ v ∈ forestChildren U p,value v)=value (p++[false])+value (p++[true]) := by
  classical
  have hne : p++[false] ≠ p++[true] := by
    intro heq
    have hh := List.append_cancel_left heq
    cases hh
  rw [forestChildren,Finset.sum_filter,Finset.sum_pair hne]
  have hif : ∀ v,(if v ∈ U then value v else 0)=value v := by
    intro v
    by_cases hv : v ∈ U
    · simp only [if_pos hv]
    · simp only [if_neg hv,hz v hv]
  rw [hif,hif]

theorem actual_bellman_node (T : ScheduleTree) (U : Finset (List Bool)) (B Λ penalty : ℝ)
    (hB : 0 ≤ B) (helig : ∀ p ∈ U,B<T.vertexValue p) (p : List Bool) (hp : p ∈ U) :
    T.splitGain p B Λ-penalty ≤ actualValue T U B Λ penalty p-
      actualValue T U B Λ penalty (p++[false])-actualValue T U B Λ penalty (p++[true]) := by
  have hroot : 0 < (T.descend p).vertexValue [] := by
    rw [T.descend_value,List.append_nil]
    exact hB.trans_lt (helig p hp)
  cases hs : T.descend p with
  | leaf xs => simp only [hs,ScheduleTree.vertexValue] at hroot; linarith
  | node left q right =>
    have hl : T.descend (p++[false])=left := by
      rw [← T.descend_append,hs]
      exact left.descend_nil
    have hr : T.descend (p++[true])=right := by
      rw [← T.descend_append,hs]
      exact right.descend_nil
    simpa only [actualValue,hs,hl,hr] using
      bellman_node_inequality left right q U (fun a => T.splitGain a B Λ-penalty) p hp

/-- The paper's root-minus-edge formula for the actual gains and actual
schedule weights, with the Bellman value defined by finite optimization. -/
theorem actual_marked_bellman (T : ScheduleTree) (U : Finset (List Bool)) (B Λ penalty : ℝ)
    (hB : 0 ≤ B) (helig : ∀ p ∈ U,B<T.vertexValue p) :
    (∑ p ∈ U,T.effectiveWeight B p*(T.splitGain p B Λ-penalty)) ≤
      (∑ p ∈ forestRoots U,T.effectiveWeight B p*actualValue T U B Λ penalty p)-
      ∑ e ∈ forestEdges U,(T.effectiveWeight B e.1-T.effectiveWeight B e.2)*actualValue T U B Λ penalty e.2 := by
  apply finite_forest_bellman U _ _ _ (fun p hp => T.effectiveWeight_nonneg B p)
  intro p hp
  rw [forest_children_value U _ (actualValue_zero_of_not_mem T U B Λ penalty)]
  have hh := actual_bellman_node T U B Λ penalty hB helig p hp
  linarith only [hh]

end
end SilverAudit.Transport
