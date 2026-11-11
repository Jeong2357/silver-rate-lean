-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RecordIncrements

namespace SilverAudit.Bands
open Silver SignedIntervals
noncomputable section
set_option maxHeartbeats 3400000

def ScheduleTree.intervalMass (T : ScheduleTree) (p : List Bool) : ℝ := 1+prefixMax (T.descend p).schedule

def ScheduleTree.virtualPivot (T : ScheduleTree) (p : List Bool) : ℝ := T.vertexValue p-1-T.leftDebt p

theorem ScheduleTree.record_good_debt_small (T : ScheduleTree) (p : List Bool) (B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1) (hg : T.IsGood p B Λ η) :
    T.leftDebt p ≤ η*(T.vertexValue p-B) := by
  obtain ⟨ha,hb,ht,haz,hz,hdef⟩ := T.actual_split_masses p B Λ hB hΛ hg.1
  have heq := good_deficit_is_debt (T.leftDebt p)
    (T.vertexValue p+prefixMax (T.descend (p++[true])).schedule) (T.vertexValue p-B) _ η ht
    (by linarith [prefixMax_nonneg (T.descend (p++[true])).schedule]) hη hdef hg.2.2
  rw [← heq]
  exact hg.2.2

/-- The source virtual split identities use literal signed prefix maxima
and chronological drawdowns; no mass-additivity assumption is supplied. -/
theorem ScheduleTree.record_virtual_split (T : ScheduleTree) (p : List Bool) (B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1) (hg : T.IsGood p B Λ η) :
    0<T.virtualPivot p ∧
    T.intervalMass p=T.intervalMass (p++[false])+T.intervalMass (p++[true])+T.virtualPivot p ∧
    drawdown (T.descend p).schedule=drawdown (T.descend (p++[true])).schedule := by
  have ht : 0<T.vertexValue p-B := sub_pos.mpr hg.1
  have hdebt := T.record_good_debt_small p B Λ η hB hΛ hη hg
  have hdlt : T.leftDebt p<T.vertexValue p-1 := by nlinarith only [hdebt,hη,ht,hB]
  have hK : 0<T.virtualPivot p := by unfold ScheduleTree.virtualPivot; linarith only [hdlt]
  refine ⟨hK,?_⟩
  have hroot : (T.descend p).vertexValue []=T.vertexValue p := by simpa using T.descend_value p []
  cases htree : T.descend p with
  | leaf xs => simp only [htree,ScheduleTree.vertexValue] at hroot; linarith [hg.1]
  | node left q right =>
    have hq : q=T.vertexValue p := by simpa only [htree,ScheduleTree.vertexValue] using hroot
    have hleft : T.descend (p++[false])=left := by
      rw [← T.descend_append,htree]
      cases left <;> rfl
    have hright : T.descend (p++[true])=right := by
      rw [← T.descend_append,htree]
      cases right <;> rfl
    have hdebtEq : T.leftDebt p=drawdown left.schedule := by unfold ScheduleTree.leftDebt; rw [hleft]
    have hreset := record_reset left.schedule right.schedule q (by rw [← hdebtEq,hq]; linarith only [hdlt])
    constructor
    · unfold ScheduleTree.intervalMass ScheduleTree.virtualPivot
      rw [htree,hleft,hright,hdebtEq]
      simp only [ScheduleTree.schedule]
      rw [← hq]
      linarith only [hreset.1]
    · rw [hright]
      exact hreset.2

theorem ScheduleTree.leftDebt_left (left right : ScheduleTree) (q : ℝ) (p : List Bool) :
    (ScheduleTree.node left q right).leftDebt (false::p)=left.leftDebt p := by
  unfold ScheduleTree.leftDebt
  simp only [List.cons_append,ScheduleTree.descend]

theorem ScheduleTree.leftDebt_right (left right : ScheduleTree) (q : ℝ) (p : List Bool) :
    (ScheduleTree.node left q right).leftDebt (true::p)=right.leftDebt p := by
  unfold ScheduleTree.leftDebt
  simp only [List.cons_append,ScheduleTree.descend]

theorem ScheduleTree.virtualPivot_left (left right : ScheduleTree) (q : ℝ) (p : List Bool) :
    (ScheduleTree.node left q right).virtualPivot (false::p)=left.virtualPivot p := by
  unfold ScheduleTree.virtualPivot
  rw [ScheduleTree.vertexValue,ScheduleTree.leftDebt_left]

theorem ScheduleTree.virtualPivot_right (left right : ScheduleTree) (q : ℝ) (p : List Bool) :
    (ScheduleTree.node left q right).virtualPivot (true::p)=right.virtualPivot p := by
  unfold ScheduleTree.virtualPivot
  rw [ScheduleTree.vertexValue,ScheduleTree.leftDebt_right]

end
end SilverAudit.Bands
