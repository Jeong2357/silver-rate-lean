-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RecordBoundaryActions

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 3200000

theorem ScheduleTree.isGood_left_iff (left right : ScheduleTree) (q B Λ η : ℝ) (p : List Bool) :
    (ScheduleTree.node left q right).IsGood (false::p) B Λ η ↔ left.IsGood p B 0 η := by
  unfold ScheduleTree.IsGood
  simp only [ScheduleTree.vertexValue,List.cons_append,ScheduleTree.paddedMass_left]

theorem ScheduleTree.isGood_right_iff (left right : ScheduleTree) (q B Λ η : ℝ) (p : List Bool) :
    (ScheduleTree.node left q right).IsGood (true::p) B Λ η ↔ right.IsGood p B Λ η := by
  unfold ScheduleTree.IsGood
  simp only [ScheduleTree.vertexValue,List.cons_append,ScheduleTree.paddedMass_right]

/-- The recursive pruning condition is exactly goodness of every actual
selected phase vertex with its original global terminal padding. -/
theorem RecordPruning.good_iff_phases_good {T : ScheduleTree} (P : RecordPruning T) (B Λ η : ℝ) :
    P.Good B Λ η ↔ ∀ e ∈ P.phases,T.IsGood e.path B Λ η := by
  induction P generalizing Λ with
  | stop T => simp only [Good,phases,List.not_mem_nil,false_implies,implies_true]
  | @split left right q L R ihL ihR =>
    constructor
    · intro hg e he
      change e ∈ L.phases.map (RecordPhase.lift false)++⟨[],L.tail,q⟩::R.phases.map (RecordPhase.lift true) at he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
        exact (ScheduleTree.isGood_left_iff left right q B Λ η f.path).mpr ((ihL 0).mp hg.2.1 f hf)
      · rcases List.mem_cons.mp he with he | he
        · subst e
          exact hg.1
        · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
          exact (ScheduleTree.isGood_right_iff left right q B Λ η f.path).mpr ((ihR Λ).mp hg.2.2 f hf)
    · intro hall
      have hroot : (⟨[],L.tail,q⟩ : RecordPhase) ∈ (RecordPruning.split q L R).phases :=
        List.mem_append_right _ List.mem_cons_self
      refine ⟨hall _ hroot,(ihL 0).mpr ?_,(ihR Λ).mpr ?_⟩
      · intro e he
        have hmem : e.lift false ∈ (RecordPruning.split q L R).phases :=
          List.mem_append_left _ (List.mem_map.mpr ⟨e,he,rfl⟩)
        exact (ScheduleTree.isGood_left_iff left right q B Λ η e.path).mp (hall _ hmem)
      · intro e he
        have hmem : e.lift true ∈ (RecordPruning.split q L R).phases :=
          List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e,he,rfl⟩))
        exact (ScheduleTree.isGood_right_iff left right q B Λ η e.path).mp (hall _ hmem)

theorem RecordPruning.good_of_joint_phases {T : ScheduleTree} (P : RecordPruning T) (B Λ η : ℝ)
    (h : ∀ e ∈ P.phases,T.IsJointGood e.path B Λ η) : P.Good B Λ η :=
  (P.good_iff_phases_good B Λ η).mpr (fun e he => (h e he).1)

end
end SilverAudit.Bands
