-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RecordVirtualSplit

namespace SilverAudit.Bands
open SignedIntervals
noncomputable section
set_option maxHeartbeats 3600000

/-- An actual ancestor-closed pruning of a finite Cartesian schedule. -/
inductive RecordPruning : ScheduleTree → Type
  | stop (T : ScheduleTree) : RecordPruning T
  | split {left right : ScheduleTree} (q : ℝ) (L : RecordPruning left) (R : RecordPruning right) :
      RecordPruning (ScheduleTree.node left q right)

def RecordPruning.Good {T : ScheduleTree} (P : RecordPruning T) (B Λ η : ℝ) : Prop :=
  match P with
  | .stop _ => True
  | @RecordPruning.split left right q L R =>
      (ScheduleTree.node left q right).IsGood [] B Λ η ∧ L.Good B 0 η ∧ R.Good B Λ η

structure RecordPhase where
  path : List Bool
  gap : List ℝ
  pivot : ℝ

def RecordPhase.lift (b : Bool) (e : RecordPhase) : RecordPhase := ⟨b::e.path,e.gap,e.pivot⟩

def RecordPhase.block (e : RecordPhase) : List ℝ := e.gap++[e.pivot]

def RecordPruning.tail {T : ScheduleTree} (P : RecordPruning T) : List ℝ :=
  match P with
  | .stop T => T.schedule
  | .split _ _ R => R.tail

def RecordPruning.phases {T : ScheduleTree} (P : RecordPruning T) : List RecordPhase :=
  match P with
  | .stop _ => []
  | .split q L R => L.phases.map (RecordPhase.lift false)++
      ⟨[],L.tail,q⟩::R.phases.map (RecordPhase.lift true)

/-- The phase view is the actual chronological original schedule, with one
unselected gap followed by each selected pivot, and a final gap. -/
theorem RecordPruning.phases_schedule {T : ScheduleTree} (P : RecordPruning T) :
    P.phases.flatMap RecordPhase.block++P.tail=T.schedule := by
  induction P with
  | stop T => simp only [phases,tail,List.flatMap_nil,List.nil_append]
  | @split left right q L R ihL ihR =>
    calc
      _ = (L.phases.flatMap RecordPhase.block++L.tail)++q::(R.phases.flatMap RecordPhase.block++R.tail) := by
        simp only [phases,tail,List.flatMap_append,List.flatMap_cons,List.flatMap_map,
          RecordPhase.block,RecordPhase.lift,Function.comp_def,List.append_assoc,List.singleton_append,List.cons_append]
        <;> rfl
      _ = left.schedule++q::right.schedule := by rw [ihL,ihR]
      _ = _ := rfl

/-- The rightmost unselected gap has precisely the drawdown of the entire
pruned interval, because every selected good split resets the record. -/
theorem RecordPruning.tail_drawdown {T : ScheduleTree} (P : RecordPruning T) (B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1) (hg : P.Good B Λ η) :
    drawdown P.tail=drawdown T.schedule := by
  induction P generalizing Λ with
  | stop T => rfl
  | @split left right q L R ihL ihR =>
    have hr := ihR Λ hΛ hg.2.2
    have hreset := (ScheduleTree.node left q right).record_virtual_split [] B Λ η hB hΛ hη hg.1
    have heq : drawdown (ScheduleTree.node left q right).schedule=drawdown right.schedule := by
      simpa only [List.nil_append,ScheduleTree.descend_nil,ScheduleTree.descend] using hreset.2.2
    exact hr.trans heq.symm

theorem RecordPruning.phases_valid {T : ScheduleTree} (P : RecordPruning T) (B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1) (hg : P.Good B Λ η) :
    ∀ e ∈ P.phases,e.pivot=T.vertexValue e.path ∧ drawdown e.gap=T.leftDebt e.path ∧ 0<T.virtualPivot e.path := by
  induction P generalizing Λ with
  | stop T => simp only [phases,List.not_mem_nil,false_implies,implies_true]
  | @split left right q L R ihL ihR =>
    intro e he
    change e ∈ L.phases.map (RecordPhase.lift false)++⟨[],L.tail,q⟩::R.phases.map (RecordPhase.lift true) at he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
      have hh := ihL 0 le_rfl hg.2.1 f hf
      simpa only [RecordPhase.lift,ScheduleTree.vertexValue,ScheduleTree.leftDebt_left,ScheduleTree.virtualPivot_left] using hh
    · rcases List.mem_cons.mp he with he | he
      · subst e
        have htail := L.tail_drawdown B 0 η hB le_rfl hη hg.2.1
        have hroot := (ScheduleTree.node left q right).record_virtual_split [] B Λ η hB hΛ hη hg.1
        refine ⟨rfl,?_,hroot.1⟩
        simpa only [ScheduleTree.leftDebt,List.nil_append,ScheduleTree.descend,ScheduleTree.descend_nil] using htail
      · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
        have hh := ihR Λ hΛ hg.2.2 f hf
        simpa only [RecordPhase.lift,ScheduleTree.vertexValue,ScheduleTree.leftDebt_right,ScheduleTree.virtualPivot_right] using hh

end
end SilverAudit.Bands
