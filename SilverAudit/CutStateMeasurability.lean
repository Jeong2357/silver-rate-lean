-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.VisibleExposure

namespace SilverAudit.Tiles
open Bands MeasureTheory Set
noncomputable section
set_option maxHeartbeats 6200000

theorem cut_state_measurable_set (T : ScheduleTree) (B : ℝ) (P : CutState → ℝ → Prop)
    (hP : ∀ s,MeasurableSet {y : ℝ | P s y}) :
    MeasurableSet {y : ℝ | P (cutState T (B+Real.exp y)) y} := by
  classical
  induction T generalizing P with
  | leaf xs => exact hP ([],[])
  | node left q right ihL ihR =>
    let G : CutState → ℝ → Prop := fun L y => P (joinCutState L (cutState right (B+Real.exp y))) y
    have hG : ∀ L,MeasurableSet {y : ℝ | G L y} := by
      intro L
      exact ihR (fun R y => P (joinCutState L R) y) (fun R => hP (joinCutState L R))
    have hselected := ihL G hG
    have hs : MeasurableSet {y : ℝ | B+Real.exp y<q} :=
      (isOpen_lt (continuous_const.add Real.continuous_exp) continuous_const).measurableSet
    have heq : {y : ℝ | P (cutState (.node left q right) (B+Real.exp y)) y}=
        ({y : ℝ | B+Real.exp y<q} ∩ {y : ℝ | G (cutState left (B+Real.exp y)) y}) ∪
          (({y : ℝ | B+Real.exp y<q})ᶜ ∩ {y : ℝ | P ([],[]) y}) := by
      ext y
      by_cases hq : B+Real.exp y<q
      · simp only [cutState,cutBlocks,rightmostFrontier,if_pos hq,Set.mem_setOf_eq,Set.mem_union,
          Set.mem_inter_iff,Set.mem_compl_iff,hq,if_true,if_false,true_and,not_true_eq_false,false_and,or_false]
        rfl
      · simp only [cutState,cutBlocks,rightmostFrontier,if_neg hq,Set.mem_setOf_eq,Set.mem_union,
          Set.mem_inter_iff,Set.mem_compl_iff,hq,if_true,if_false,false_and,not_false_eq_true,true_and,false_or]
    rw [heq]
    exact (hs.inter hselected).union (hs.compl.inter (hP ([],[])))

def visibleStartSet (T : ScheduleTree) (Outer A : Finset (List Bool))
    (u B Λ η L : ℝ) (v : List Bool) : Set ℝ :=
  {y : ℝ | v ∈ activeStartVertices T (B+Real.exp y) (VisibleTilePair T Outer A u B Λ η L y)}

theorem visibleStartSet_measurable (T : ScheduleTree) (Outer A : Finset (List Bool))
    (u B Λ η L : ℝ) (v : List Bool) : MeasurableSet (visibleStartSet T Outer A u B Λ η L v) := by
  have hh := cut_state_measurable_set T B (fun s y => stateVisibleStart T Outer A u B η L s y v)
    (fun s => stateVisibleStart_measurable T Outer A u B η L s v)
  have heq : {y : ℝ | stateVisibleStart T Outer A u B η L (cutState T (B+Real.exp y)) y v}=
      visibleStartSet T Outer A u B Λ η L v := by
    ext y
    exact stateVisibleStart_iff T Outer A u B Λ η L y v
  rwa [heq] at hh

theorem visibleStartSet_window (T : ScheduleTree) (Outer A : Finset (List Bool))
    (u B Λ η L : ℝ) (v : List Bool) :
    visibleStartSet T Outer A u B Λ η L v ⊆
      Icc (Real.log (T.vertexValue v-B)+Real.log Silver.rho/4)
        (Real.log (T.vertexValue v-B)+Real.log Silver.rho/2) := by
  intro y hy
  change v ∈ activeStartVertices T (B+Real.exp y) (VisibleTilePair T Outer A u B Λ η L y) at hy
  unfold activeStartVertices at hy
  obtain ⟨p,hp,heq⟩ := Finset.mem_image.mp hy
  have hh := (activeCutPairs_mem T _ _ p hp).2.window
  rwa [heq] at hh

end
end SilverAudit.Tiles
