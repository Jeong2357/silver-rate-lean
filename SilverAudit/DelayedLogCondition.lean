-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.DelayedBandLemma

namespace SilverAudit.Bands
open Silver
noncomputable section
set_option maxHeartbeats 2600000

/-- Exact source logarithmic gap when the child has a positive effective
root; the exponential predicate also handles children without such a root. -/
theorem ScheduleTree.delayedChild_log_iff (T : ScheduleTree) (p : List Bool) (b : Bool) (B l ell : ℝ)
    (hp : B<T.vertexValue p) (hc : B<T.vertexValue (p++[b])) :
    T.DelayedChild p b B l ell ↔
      ell<Real.log (T.vertexValue p-B)-max (Real.log (T.vertexValue (p++[b])-B)) l := by
  have ht := sub_pos.mpr hp
  have hv := sub_pos.mpr hc
  have hright : Real.exp (-ell)*(T.vertexValue p-B)=Real.exp (Real.log (T.vertexValue p-B)-ell) := by
    rw [Real.exp_sub,Real.exp_neg,Real.exp_log ht]
    ring
  have hleft : max (max (T.vertexValue (p++[b])-B) 0) (Real.exp l)=
      Real.exp (max (Real.log (T.vertexValue (p++[b])-B)) l) := by
    rw [max_eq_left hv.le]
    by_cases hlog : Real.log (T.vertexValue (p++[b])-B) ≤ l
    · rw [max_eq_right hlog,max_eq_right ((Real.log_le_iff_le_exp hv).mp hlog)]
    · have hlog' := (lt_of_not_ge hlog).le
      rw [max_eq_left hlog',max_eq_left ((Real.le_log_iff_exp_le hv).mp hlog'),Real.exp_log hv]
  unfold ScheduleTree.DelayedChild
  rw [hleft,hright,Real.exp_lt_exp]
  constructor <;> intro h <;> linarith

/-- With no effective child root, the source convention y_I=-infinity
reduces the delayed condition exactly to the lower threshold gap. -/
theorem ScheduleTree.delayedChild_no_root_iff (T : ScheduleTree) (p : List Bool) (b : Bool) (B l ell : ℝ)
    (hp : B<T.vertexValue p) (hc : T.vertexValue (p++[b]) ≤ B) :
    T.DelayedChild p b B l ell ↔ ell<Real.log (T.vertexValue p-B)-l := by
  have ht := sub_pos.mpr hp
  have hright : Real.exp (-ell)*(T.vertexValue p-B)=Real.exp (Real.log (T.vertexValue p-B)-ell) := by
    rw [Real.exp_sub,Real.exp_neg,Real.exp_log ht]
    ring
  unfold ScheduleTree.DelayedChild
  rw [max_eq_right (by linarith : T.vertexValue (p++[b])-B ≤ 0),max_eq_right (Real.exp_nonneg l),hright,Real.exp_lt_exp]
  constructor <;> intro h <;> linarith

end
end SilverAudit.Bands
