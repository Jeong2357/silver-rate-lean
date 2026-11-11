-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CutBlockApproximation

namespace SilverAudit.Tiles
open Bands Glue SignedIntervals
noncomputable section
set_option maxHeartbeats 6200000

theorem CutBlock.approxFactor_nonneg (T : ScheduleTree) (ε : ℝ) (I : CutBlock) :
    0 ≤ I.approxFactor T ε := sq_nonneg _

theorem CutBlock.approxFactor_le_exact (T : ScheduleTree) (I : CutBlock) (ε : ℝ)
    (hε : 0 ≤ ε) (hI : 2<T.vertexValue I.pivot) : I.approxFactor T ε ≤ I.approxFactor T 0 := by
  have hphi := ArcCost.phi_positive _ (prefixMax_nonneg (T.descend I.gap).schedule)
  have hn : 0 ≤ T.vertexValue I.pivot-2 := by linarith
  have hdiv : (T.vertexValue I.pivot-2)/(ArcCost.phi (prefixMax (T.descend I.gap).schedule)+ε) ≤
      (T.vertexValue I.pivot-2)/ArcCost.phi (prefixMax (T.descend I.gap).schedule) :=
    div_le_div_of_nonneg_left hn hphi (by linarith)
  have hnn : 0 ≤ (T.vertexValue I.pivot-2)/(ArcCost.phi (prefixMax (T.descend I.gap).schedule)+ε) :=
    div_nonneg hn (by linarith)
  simpa only [CutBlock.approxFactor,add_zero] using (sq_le_sq₀ hnn (hnn.trans hdiv)).mpr hdiv

theorem SourcePair.factor_nonneg {T : ScheduleTree} {u Λ C cstar : ℝ} (P : SourcePair T u Λ C cstar) :
    0 ≤ P.factor := by unfold SourcePair.factor; positivity

/-- A selected pair, together with all ordinary cut blocks until the next
selected pair. Ordinary denominators have not yet been approximated. -/
structure PlannedPair (T : ScheduleTree) (u Λ C cstar : ℝ) where
  first : CutBlock
  second : CutBlock
  ordinary : List CutBlock
  complete : CompleteResult T first.gap second.gap first.pivot u Λ cstar
  shallow : ShallowExtension T second.gap (T.vertexValue second.pivot) u Λ C
  first_above : 2<T.vertexValue first.pivot
  second_above : 2<T.vertexValue second.pivot
  ordinary_above : ∀ I ∈ ordinary,2<T.vertexValue I.pivot

def PlannedPair.blocks {T : ScheduleTree} {u Λ C cstar : ℝ} (P : PlannedPair T u Λ C cstar) : List CutBlock :=
  P.first::P.second::P.ordinary

def PlannedPair.score {T : ScheduleTree} {u Λ C cstar : ℝ} (P : PlannedPair T u Λ C cstar) : ℝ :=
  completeScore T P.first.gap (tileDepth u) Λ cstar-
    8*drawdown (T.descend P.first.gap).schedule/T.vertexValue P.first.pivot-
    fallbackPenalty T P.second.gap u Λ C

theorem PlannedPair.approximate {T : ScheduleTree} {u Λ C cstar : ℝ}
    (P : PlannedPair T u Λ C cstar) (ε : ℝ) (hε : 0<ε) :
    ∃ Q : SourcePair T u Λ C cstar,
      Q.steps=P.blocks.flatMap (CutBlock.steps T) ∧
      (P.blocks.map (CutBlock.approxFactor T ε)).prod ≤ Q.factor ∧ Q.score=P.score := by
  obtain ⟨arcs,hsteps,hfactor⟩ := approximate_cut_blocks T P.ordinary P.ordinary_above ε hε
  let Q : SourcePair T u Λ C cstar := {
    v := P.first.gap
    r := P.second.gap
    p := P.first.pivot
    h := T.vertexValue P.second.pivot
    arcCount := P.ordinary.length
    arcs := arcs
    complete := P.complete
    shallow := P.shallow
    exterior := P.first_above
  }
  refine ⟨Q,?_,?_,rfl⟩
  · simp only [Q,SourcePair.steps,PlannedPair.blocks,List.flatMap_cons,CutBlock.steps,hsteps,List.append_assoc]
  · have hf := CutBlock.approxFactor_le_exact T P.first ε hε.le P.first_above
    have hs := CutBlock.approxFactor_le_exact T P.second ε hε.le P.second_above
    have hrest : 0 ≤ (P.ordinary.map (CutBlock.approxFactor T ε)).prod :=
      List.prod_nonneg (fun x hx => by
        obtain ⟨I,hI,rfl⟩ := List.mem_map.mp hx
        exact CutBlock.approxFactor_nonneg T ε I)
    have hprod := mul_le_mul (mul_le_mul hf hs
      (CutBlock.approxFactor_nonneg T ε P.second) (CutBlock.approxFactor_nonneg T 0 P.first))
      hfactor hrest (mul_nonneg (CutBlock.approxFactor_nonneg T 0 P.first) (CutBlock.approxFactor_nonneg T 0 P.second))
    simp only [PlannedPair.blocks,List.map_cons,List.prod_cons] at *
    dsimp only [Q,SourcePair.factor]
    simp only [CutBlock.approxFactor,add_zero] at hprod ⊢
    nlinarith only [hprod]

theorem approximate_planned_pairs {T : ScheduleTree} {u Λ C cstar : ℝ}
    (pairs : List (PlannedPair T u Λ C cstar)) (ε : ℝ) (hε : 0<ε) :
    ∃ actual : List (SourcePair T u Λ C cstar),
      actual.flatMap SourcePair.steps=(pairs.flatMap PlannedPair.blocks).flatMap (CutBlock.steps T) ∧
      ((pairs.flatMap PlannedPair.blocks).map (CutBlock.approxFactor T ε)).prod ≤ (actual.map SourcePair.factor).prod ∧
      (actual.map SourcePair.score).sum=(pairs.map PlannedPair.score).sum := by
  induction pairs with
  | nil => exact ⟨[],rfl,le_rfl,rfl⟩
  | cons P pairs ih =>
    obtain ⟨Q,hQsteps,hQfactor,hQscore⟩ := P.approximate ε hε
    obtain ⟨actual,hsteps,hfactor,hscore⟩ := ih
    refine ⟨Q::actual,?_,?_,?_⟩
    · simp only [List.flatMap_cons,List.flatMap_append,hQsteps,hsteps]
    · simp only [List.flatMap_cons,List.map_append,List.prod_append,List.map_cons,List.prod_cons]
      apply mul_le_mul hQfactor hfactor
      · exact List.prod_nonneg (fun x hx => by
          obtain ⟨I,hI,rfl⟩ := List.mem_map.mp hx
          exact CutBlock.approxFactor_nonneg T ε I)
      · exact Q.factor_nonneg
    · simp only [List.map_cons,List.sum_cons,hQscore,hscore]

end
end SilverAudit.Tiles
