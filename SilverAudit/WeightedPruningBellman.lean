-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.PruningBellman

namespace SilverAudit.Transport
open Bands
noncomputable section
set_option maxHeartbeats 5800000

def weightedRewards (T : ScheduleTree) (U : Finset (List Bool)) (reward weight : List Bool → ℝ) (path : List Bool) : ℝ :=
  match T with
  | .leaf _ => 0
  | .node left _ right => (if path ∈ U then weight path*reward path else 0)+
      weightedRewards left U reward weight (path++[false])+weightedRewards right U reward weight (path++[true])

/-- The exact sum of w_v V_v over roots of the induced U-forest. -/
def rootPotential (T : ScheduleTree) (U : Finset (List Bool)) (reward weight : List Bool → ℝ)
    (path : List Bool) (parentActive : Bool) : ℝ :=
  match T with
  | .leaf _ => 0
  | .node left _ right => if path ∈ U then
      (if parentActive then 0 else weight path*bellmanValue T U reward path)+
        rootPotential left U reward weight (path++[false]) true+rootPotential right U reward weight (path++[true]) true
    else rootPotential left U reward weight (path++[false]) false+rootPotential right U reward weight (path++[true]) false

/-- The exact sum of (w_parent-w_child) V_child over induced forest edges. -/
def edgeLoss (T : ScheduleTree) (U : Finset (List Bool)) (reward weight : List Bool → ℝ)
    (path : List Bool) (parentActive : Bool) (parentWeight : ℝ) : ℝ :=
  match T with
  | .leaf _ => 0
  | .node left _ right => if path ∈ U then
      (if parentActive then (parentWeight-weight path)*bellmanValue T U reward path else 0)+
        edgeLoss left U reward weight (path++[false]) true (weight path)+
        edgeLoss right U reward weight (path++[true]) true (weight path)
    else edgeLoss left U reward weight (path++[false]) false (weight path)+
      edgeLoss right U reward weight (path++[true]) false (weight path)

def bellmanBudget (T : ScheduleTree) (U : Finset (List Bool)) (reward weight : List Bool → ℝ)
    (path : List Bool) (parentActive : Bool) (parentWeight : ℝ) : ℝ :=
  match T with
  | .leaf _ => 0
  | .node left _ right => if path ∈ U then
      (weight path-(if parentActive then parentWeight else 0))*bellmanValue T U reward path+
        bellmanBudget left U reward weight (path++[false]) true (weight path)+
        bellmanBudget right U reward weight (path++[true]) true (weight path)
    else bellmanBudget left U reward weight (path++[false]) false (weight path)+
      bellmanBudget right U reward weight (path++[true]) false (weight path)

theorem bellmanBudget_decomposition (T : ScheduleTree) (U : Finset (List Bool)) (reward weight : List Bool → ℝ)
    (path : List Bool) (parentActive : Bool) (parentWeight : ℝ) :
    bellmanBudget T U reward weight path parentActive parentWeight=
      rootPotential T U reward weight path parentActive-edgeLoss T U reward weight path parentActive parentWeight := by
  induction T generalizing path parentActive parentWeight with
  | leaf xs => simp only [bellmanBudget,rootPotential,edgeLoss,sub_self]
  | node left q right ihL ihR =>
    by_cases hp : path ∈ U <;> cases parentActive <;>
      simp [bellmanBudget,rootPotential,edgeLoss,hp,ihL,ihR] <;> ring

theorem weighted_bellman_boundary (T : ScheduleTree) (U : Finset (List Bool)) (reward weight : List Bool → ℝ)
    (hw : ∀ p,0 ≤ weight p) (path : List Bool) (parentActive : Bool) (parentWeight : ℝ) :
    weightedRewards T U reward weight path-(if parentActive then parentWeight*bellmanValue T U reward path else 0) ≤
      bellmanBudget T U reward weight path parentActive parentWeight := by
  induction T generalizing path parentActive parentWeight with
  | leaf xs => simp [weightedRewards,bellmanValue,bellmanBudget]
  | node left q right ihL ihR =>
    by_cases hp : path ∈ U
    · have hl := ihL (path++[false]) true (weight path)
      have hr := ihR (path++[true]) true (weight path)
      have hpoint := mul_le_mul_of_nonneg_left (bellman_node_inequality left right q U reward path hp) (hw path)
      simp at hl hr
      cases parentActive <;>
        simp [weightedRewards,bellmanBudget,hp] <;>
        nlinarith only [hl,hr,hpoint]
    · have hl := ihL (path++[false]) false (weight path)
      have hr := ihR (path++[true]) false (weight path)
      have hzero : bellmanValue (.node left q right) U reward path=0 := by rw [bellmanValue,if_neg hp]
      simp at hl hr
      simpa [weightedRewards,bellmanBudget,hp,hzero] using add_le_add hl hr

/-- The marked Bellman inequality for the literal induced finite forest,
including arbitrary excluded vertices and all disconnected U-components. -/
theorem weighted_bellman_inequality (T : ScheduleTree) (U : Finset (List Bool)) (reward weight : List Bool → ℝ)
    (hw : ∀ p,0 ≤ weight p) (path : List Bool) :
    weightedRewards T U reward weight path ≤ rootPotential T U reward weight path false-
      edgeLoss T U reward weight path false 0 := by
  have hh := weighted_bellman_boundary T U reward weight hw path false 0
  simpa [bellmanBudget_decomposition] using hh

end
end SilverAudit.Transport
