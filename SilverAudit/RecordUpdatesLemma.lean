-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RecordPruningGood

namespace SilverAudit.Bands
open SignedIntervals
noncomputable section
set_option maxHeartbeats 3600000

/-- The following exterior pivot absorbs exactly the drawdown of any
suffix of its actual left interval, with a positive virtual pivot. -/
theorem exterior_record_update (T : ScheduleTree) (p : List Bool) (xs : List ℝ) (B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1) (hg : T.IsGood p B Λ η)
    (hsuffix : xs <:+ (T.descend (p++[false])).schedule) :
    0<T.vertexValue p-1-drawdown xs ∧
    (recordIncrements xs++[T.vertexValue p-drawdown xs]).sum=(xs++[T.vertexValue p]).sum ∧
    ∀ (m : ℕ) (x g : Problem.Space m),
      Problem.iterate (xs++[T.vertexValue p]) (fun _ => g) x=
        Problem.iterate (recordIncrements xs++[T.vertexValue p-drawdown xs]) (fun _ => g) x := by
  obtain ⟨before,hbefore⟩ := hsuffix
  have hdebt : drawdown xs ≤ T.leftDebt p := by
    have hh := suffix_drawdown_mono before xs
    change drawdown xs ≤ drawdown (T.descend (p++[false])).schedule
    rwa [hbefore] at hh
  have hvirtual := (T.record_virtual_split p B Λ η hB hΛ hη hg).1
  have hpos : 0<T.vertexValue p-1-drawdown xs := by
    unfold ScheduleTree.virtualPivot at hvirtual
    linarith only [hvirtual,hdebt]
  refine ⟨hpos,record_corrected_block_sum xs (T.vertexValue p),?_⟩
  intro m x g
  rw [constant_gradient_iterate,constant_gradient_iterate,record_corrected_block_sum xs (T.vertexValue p)]

/-- The complete record-updates lemma on an actual good pruning. Original
and replacement phase boundaries are literal fixed-gradient GD iterates. -/
theorem record_updates_lemma (T : ScheduleTree) (P : RecordPruning T) (B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1)
    (hgood : ∀ e ∈ P.phases,T.IsJointGood e.path B Λ η) :
    P.phases.flatMap RecordPhase.block++P.tail=T.schedule ∧
    (∀ e ∈ P.phases,0<T.virtualPivot e.path ∧
      T.intervalMass e.path=T.intervalMass (e.path++[false])+T.intervalMass (e.path++[true])+T.virtualPivot e.path ∧
      drawdown (T.descend e.path).schedule=drawdown (T.descend (e.path++[true])).schedule ∧
      drawdown e.gap=T.leftDebt e.path ∧ (e.transformed T).sum=e.block.sum) ∧
    drawdown P.tail=drawdown T.schedule ∧
    (∀ b ∈ P.transformedSchedule,0 ≤ b) ∧ P.transformedSchedule.length=T.schedule.length ∧
    ∀ (m : ℕ) (gradient : List Bool → Problem.Space m) (x : Problem.Space m) (j : ℕ),
      (P.phases.take j).foldl (fun x e => Problem.iterate e.block (fun _ => gradient e.path) x) x=
        (P.phases.take j).foldl (fun x e => Problem.iterate (e.transformed T) (fun _ => gradient e.path) x) x := by
  have hg := P.good_of_joint_phases B Λ η hgood
  refine ⟨P.phases_schedule,?_,P.tail_drawdown B Λ η hB hΛ hη hg,
    P.transformedSchedule_nonneg B Λ η hB hΛ hη hg,P.transformedSchedule_length,?_⟩
  · intro e he
    have hsplit := T.record_virtual_split e.path B Λ η hB hΛ hη (hgood e he).1
    have hvalid := P.phases_valid B Λ η hB hΛ hη hg e he
    exact ⟨hsplit.1,hsplit.2.1,hsplit.2.2,hvalid.2.1,e.transformed_sum T hvalid.1 hvalid.2.1⟩
  · intro m gradient x j
    exact P.phase_boundaries B Λ η hB hΛ hη hg m gradient x j

end
end SilverAudit.Bands
