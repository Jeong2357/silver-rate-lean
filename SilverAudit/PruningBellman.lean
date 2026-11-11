-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CompleteTileLemma

namespace SilverAudit.Transport
open Bands
noncomputable section
set_option maxHeartbeats 5200000

def PruningAllowed {T : ScheduleTree} (P : RecordPruning T) (U : Finset (List Bool)) (path : List Bool) : Prop :=
  match P with
  | .stop _ => True
  | .split _ L R => path ∈ U ∧ PruningAllowed L U (path++[false]) ∧ PruningAllowed R U (path++[true])

def pruningScore {T : ScheduleTree} (P : RecordPruning T) (reward : List Bool → ℝ) (path : List Bool) : ℝ :=
  match P with
  | .stop _ => 0
  | .split _ L R => reward path+pruningScore L reward (path++[false])+pruningScore R reward (path++[true])

/-- Exact finite Bellman value of ancestor-closed prunings whose selected
vertices belong to U. The empty pruning contributes zero. -/
def bellmanValue (T : ScheduleTree) (U : Finset (List Bool)) (reward : List Bool → ℝ) (path : List Bool) : ℝ :=
  match T with
  | .leaf _ => 0
  | .node left _ right => if path ∈ U then
      max 0 (reward path+bellmanValue left U reward (path++[false])+bellmanValue right U reward (path++[true])) else 0

theorem bellmanValue_nonneg (T : ScheduleTree) (U : Finset (List Bool)) (reward : List Bool → ℝ) (path : List Bool) :
    0 ≤ bellmanValue T U reward path := by
  cases T with
  | leaf xs => exact le_rfl
  | node left q right =>
    unfold bellmanValue
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl

theorem bellmanValue_mono (T : ScheduleTree) (U V : Finset (List Bool)) (reward : List Bool → ℝ)
    (hUV : U ⊆ V) (path : List Bool) : bellmanValue T U reward path ≤ bellmanValue T V reward path := by
  induction T generalizing path with
  | leaf xs => exact le_rfl
  | node left q right ihL ihR =>
    by_cases hp : path ∈ U
    · rw [bellmanValue,bellmanValue,if_pos hp,if_pos (hUV hp)]
      apply max_le_max le_rfl
      linarith only [ihL (path++[false]),ihR (path++[true])]
    · rw [bellmanValue,if_neg hp]
      exact bellmanValue_nonneg _ _ _ _

theorem pruningScore_le_bellman {T : ScheduleTree} (P : RecordPruning T) (U : Finset (List Bool))
    (reward : List Bool → ℝ) (path : List Bool) (ha : PruningAllowed P U path) :
    pruningScore P reward path ≤ bellmanValue T U reward path := by
  induction P generalizing path with
  | stop T => exact bellmanValue_nonneg _ _ _ _
  | @split left right q L R ihL ihR =>
    rw [bellmanValue,if_pos ha.1]
    have hl := ihL (path++[false]) ha.2.1
    have hr := ihR (path++[true]) ha.2.2
    have hs : pruningScore (.split q L R) reward path ≤
        reward path+bellmanValue left U reward (path++[false])+bellmanValue right U reward (path++[true]) := by
      unfold pruningScore
      linarith only [hl,hr]
    exact hs.trans (le_max_right _ _)

/-- The maximum is attained by an actual finite pruning; the recurrence
is not an assumed optimization principle. -/
theorem bellmanValue_attained (T : ScheduleTree) (U : Finset (List Bool)) (reward : List Bool → ℝ) (path : List Bool) :
    ∃ P : RecordPruning T,PruningAllowed P U path ∧ pruningScore P reward path=bellmanValue T U reward path := by
  induction T generalizing path with
  | leaf xs => exact ⟨.stop _,True.intro,rfl⟩
  | node left q right ihL ihR =>
    by_cases hp : path ∈ U
    · obtain ⟨L,hL,hLs⟩ := ihL (path++[false])
      obtain ⟨R,hR,hRs⟩ := ihR (path++[true])
      by_cases hs : 0 ≤ reward path+bellmanValue left U reward (path++[false])+bellmanValue right U reward (path++[true])
      · refine ⟨.split q L R,⟨hp,hL,hR⟩,?_⟩
        simp only [pruningScore,hLs,hRs,bellmanValue,if_pos hp,max_eq_right hs]
      · refine ⟨.stop _,True.intro,?_⟩
        simp only [pruningScore,bellmanValue,if_pos hp,max_eq_left (le_of_lt (lt_of_not_ge hs))]
    · refine ⟨.stop _,True.intro,?_⟩
      simp only [pruningScore,bellmanValue,if_neg hp]

theorem bellmanValue_le_of_pruning_bounds (T : ScheduleTree) (U : Finset (List Bool))
    (reward : List Bool → ℝ) (path : List Bool) (bound : ℝ)
    (hb : ∀ P : RecordPruning T,PruningAllowed P U path → pruningScore P reward path ≤ bound) :
    bellmanValue T U reward path ≤ bound := by
  obtain ⟨P,hP,heq⟩ := bellmanValue_attained T U reward path
  rw [← heq]
  exact hb P hP

theorem bellman_node_inequality (left right : ScheduleTree) (q : ℝ) (U : Finset (List Bool))
    (reward : List Bool → ℝ) (path : List Bool) (hp : path ∈ U) :
    reward path ≤ bellmanValue (.node left q right) U reward path-
      bellmanValue left U reward (path++[false])-bellmanValue right U reward (path++[true]) := by
  rw [bellmanValue,if_pos hp]
  have hh := le_max_right 0 (reward path+bellmanValue left U reward (path++[false])+bellmanValue right U reward (path++[true]))
  linarith only [hh]

end
end SilverAudit.Transport
