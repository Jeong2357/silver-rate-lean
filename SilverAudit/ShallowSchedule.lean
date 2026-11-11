-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ShallowGluedData

namespace SilverAudit.Bands
open SignedIntervals
noncomputable section
set_option maxHeartbeats 3600000

theorem ScheduleTree.schedule_split (T : ScheduleTree) (p : List Bool) (hp : 0<T.vertexValue p) :
    (T.descend p).schedule=(T.descend (p++[false])).schedule++[T.vertexValue p]++(T.descend (p++[true])).schedule := by
  have hroot := T.descend_value p []
  simp only [List.append_nil] at hroot
  cases heq : T.descend p with
  | leaf xs => simp only [heq,ScheduleTree.vertexValue] at hroot; linarith only [hroot,hp]
  | node left q right =>
    have hq : q=T.vertexValue p := by simpa only [heq,ScheduleTree.vertexValue] using hroot
    have hleft : T.descend (p++[false])=left := by rw [← T.descend_append,heq]; cases left <;> rfl
    have hright : T.descend (p++[true])=right := by rw [← T.descend_append,heq]; cases right <;> rfl
    rw [hleft,hright,← hq]
    simp only [ScheduleTree.schedule,List.append_assoc,List.singleton_append]

theorem ScheduleTree.pivot_after_left_sum (T : ScheduleTree) (p : List Bool) :
    (T.descend (p++[false])).schedule.sum+T.vertexValue p=T.intervalMass (p++[false])+T.virtualPivot p := by
  unfold ScheduleTree.intervalMass ScheduleTree.virtualPivot ScheduleTree.leftDebt drawdown
  ring

/-- The two constant-gradient boundary sums are the literal original
signed gap sums at rLL/rL and rLR/r. -/
theorem shallow_phase_sums (T : ScheduleTree) (p : List Bool) (B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1) (hL : T.IsGood (p++[false]) B Λ η) :
    (T.descend ((p++[false])++[false])).schedule.sum+T.vertexValue (p++[false])=
      T.intervalMass ((p++[false])++[false])+T.virtualPivot (p++[false]) ∧
    (T.descend ((p++[false])++[true])).schedule.sum+T.vertexValue p=
      T.intervalMass ((p++[false])++[true])+T.virtualPivot p := by
  refine ⟨T.pivot_after_left_sum (p++[false]),?_⟩
  have hdraw := (T.record_virtual_split (p++[false]) B Λ η hB hΛ hη hL).2.2
  unfold ScheduleTree.intervalMass ScheduleTree.virtualPivot ScheduleTree.leftDebt
  rw [hdraw]
  unfold drawdown
  ring

theorem ScheduleTree.two_level_schedule (T : ScheduleTree) (p : List Bool)
    (hp : 0<T.vertexValue p) (hL : 0<T.vertexValue (p++[false])) (hR : 0<T.vertexValue (p++[true])) :
    (T.descend p).schedule=
      ((T.descend ((p++[false])++[false])).schedule++[T.vertexValue (p++[false])])++
      ((T.descend ((p++[false])++[true])).schedule++[T.vertexValue p])++
      ((T.descend ((p++[true])++[false])).schedule++[T.vertexValue (p++[true])])++
      (T.descend ((p++[true])++[true])).schedule := by
  rw [T.schedule_split p hp,T.schedule_split (p++[false]) hL,T.schedule_split (p++[true]) hR]
  simp only [List.append_assoc]

theorem ScheduleTree.effectiveGain_eq_virtual (T : ScheduleTree) (p : List Bool) (Λ : ℝ)
    (hterm : terminalPathPadding p Λ=0) :
    T.effectiveGain p Λ=Silver.gain (T.intervalMass (p++[false])) (T.intervalMass (p++[true]))
      (T.virtualPivot p) (T.intervalMass p) := by
  rw [T.effectiveGain_nonterminal p Λ hterm]
  unfold Silver.gain ScheduleTree.intervalMass ScheduleTree.virtualPivot
  congr 1
  ring

end
end SilverAudit.Bands
