-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RecordUpdatesLemma

namespace SilverAudit.Bands
open SignedIntervals
noncomputable section
set_option maxHeartbeats 2600000

/-- Every all-right descendant is a chronological suffix of its actual
ancestor interval, also when a path reaches a nonpositive leaf interval. -/
theorem ScheduleTree.right_chain_suffix (T : ScheduleTree) (j : ℕ) :
    (T.descend (List.replicate j true)).schedule <:+ T.schedule := by
  induction j generalizing T with
  | zero => simpa only [List.replicate_zero,ScheduleTree.descend_nil] using List.suffix_refl T.schedule
  | succ j ih =>
    cases T with
    | leaf xs => simp [List.replicate_succ,ScheduleTree.descend,ScheduleTree.schedule]
    | node left q right =>
      have hright : right.schedule <:+ (ScheduleTree.node left q right).schedule :=
        ⟨left.schedule++[q],by simp only [ScheduleTree.schedule,List.append_assoc,List.singleton_append]⟩
      simpa only [List.replicate_succ,ScheduleTree.descend] using (ih right).trans hright

/-- The paper's following exterior pivot p for an interval p L R^j has
the literal corrected pivot and preserves its next phase boundary. -/
theorem right_chain_exterior_update (T : ScheduleTree) (p : List Bool) (j : ℕ) (B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1) (hg : T.IsGood p B Λ η) :
    let xs := (T.descend ((p++[false])++List.replicate j true)).schedule
    0<T.vertexValue p-1-drawdown xs ∧
    (recordIncrements xs++[T.vertexValue p-drawdown xs]).sum=(xs++[T.vertexValue p]).sum ∧
    ∀ (m : ℕ) (x g : Problem.Space m),
      Problem.iterate (xs++[T.vertexValue p]) (fun _ => g) x=
        Problem.iterate (recordIncrements xs++[T.vertexValue p-drawdown xs]) (fun _ => g) x := by
  have hsuffix := (T.descend (p++[false])).right_chain_suffix j
  rw [T.descend_append] at hsuffix
  exact exterior_record_update T p _ B Λ η hB hΛ hη hg hsuffix

end
end SilverAudit.Bands
