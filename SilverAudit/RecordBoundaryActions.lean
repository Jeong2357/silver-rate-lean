-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RecordPruningData

namespace SilverAudit.Bands
open SignedIntervals
noncomputable section
set_option maxHeartbeats 3800000

def RecordPhase.transformed (T : ScheduleTree) (e : RecordPhase) : List ℝ :=
  recordIncrements e.gap++[1+T.virtualPivot e.path]

theorem RecordPhase.transformed_sum (T : ScheduleTree) (e : RecordPhase)
    (hp : e.pivot=T.vertexValue e.path) (hd : drawdown e.gap=T.leftDebt e.path) :
    (e.transformed T).sum=e.block.sum := by
  have heq : 1+T.virtualPivot e.path=e.pivot-drawdown e.gap := by
    unfold ScheduleTree.virtualPivot
    rw [hp,hd]
    ring
  unfold transformed RecordPhase.block
  rw [heq]
  exact record_corrected_block_sum e.gap e.pivot

theorem RecordPhase.transformed_nonneg (T : ScheduleTree) (e : RecordPhase) (hK : 0<T.virtualPivot e.path) :
    ∀ b ∈ e.transformed T,0 ≤ b := by
  intro b hb
  rcases List.mem_append.mp hb with hb | hb
  · exact recordIncrements_nonneg e.gap b hb
  · have heq := List.mem_singleton.mp hb
    rw [heq]
    linarith

theorem RecordPhase.transformed_length (T : ScheduleTree) (e : RecordPhase) :
    (e.transformed T).length=e.block.length := by
  simp only [transformed,block,List.length_append,List.length_singleton,recordIncrements_length]

theorem constant_gradient_iterate {m : ℕ} (xs : List ℝ) (x g : Problem.Space m) :
    Problem.iterate xs (fun _ => g) x=x-xs.sum • g := by
  unfold Problem.iterate
  induction xs generalizing x with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons,ih]
    simp only [List.sum_cons,add_smul]
    abel

theorem foldl_eq_of_actions {α E : Type*} (xs : List α) (f g : E → α → E)
    (h : ∀ a ∈ xs,∀ x : E,f x a=g x a) (x : E) : xs.foldl f x=xs.foldl g x := by
  induction xs generalizing x with
  | nil => rfl
  | cons a xs ih =>
    rw [List.foldl_cons,List.foldl_cons,h a (List.mem_cons_self) x]
    exact ih (fun b hb => h b (List.mem_cons_of_mem a hb)) (g x a)

/-- Actual fixed-gradient GD phases have equal positions after every
selected pivot, for arbitrary choices of the phase gradients. -/
theorem RecordPruning.phase_boundaries {T : ScheduleTree} (P : RecordPruning T) (B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1) (hg : P.Good B Λ η)
    (m : ℕ) (gradient : List Bool → Problem.Space m) (x : Problem.Space m) (j : ℕ) :
    (P.phases.take j).foldl (fun x e => Problem.iterate e.block (fun _ => gradient e.path) x) x=
      (P.phases.take j).foldl (fun x e => Problem.iterate (e.transformed T) (fun _ => gradient e.path) x) x := by
  apply foldl_eq_of_actions
  intro e he y
  have hvalid := P.phases_valid B Λ η hB hΛ hη hg e (List.mem_of_mem_take he)
  rw [constant_gradient_iterate,constant_gradient_iterate,e.transformed_sum T hvalid.1 hvalid.2.1]

def RecordPruning.transformedSchedule {T : ScheduleTree} (P : RecordPruning T) : List ℝ :=
  P.phases.flatMap (RecordPhase.transformed T)++recordIncrements P.tail

theorem RecordPruning.transformedSchedule_nonneg {T : ScheduleTree} (P : RecordPruning T) (B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1) (hg : P.Good B Λ η) :
    ∀ b ∈ P.transformedSchedule,0 ≤ b := by
  intro b hb
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨e,he,hbe⟩ := List.mem_flatMap.mp hb
    exact e.transformed_nonneg T (P.phases_valid B Λ η hB hΛ hη hg e he).2.2 b hbe
  · exact recordIncrements_nonneg P.tail b hb

theorem RecordPruning.transformedSchedule_length {T : ScheduleTree} (P : RecordPruning T) :
    P.transformedSchedule.length=T.schedule.length := by
  have hflat : (P.phases.flatMap (RecordPhase.transformed T)).length=(P.phases.flatMap RecordPhase.block).length := by
    rw [List.length_flatMap,List.length_flatMap]
    apply congrArg List.sum
    apply List.map_congr_left
    intro e he
    exact e.transformed_length T
  have horig := congrArg List.length P.phases_schedule
  simp only [transformedSchedule,List.length_append,recordIncrements_length,hflat]
  simpa only [List.length_append] using horig

end
end SilverAudit.Bands
