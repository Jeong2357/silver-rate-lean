-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.BandCutPairConstruction

namespace SilverAudit.Tiles
open Bands MeasureTheory Set
noncomputable section
set_option maxHeartbeats 6000000

abbrev CutState := List CutBlock × List Bool

def cutState (T : ScheduleTree) (θ : ℝ) : CutState := (cutBlocks T θ,rightmostFrontier T θ)

def joinCutState (L R : CutState) : CutState :=
  (L.1.map (CutBlock.lift false)++⟨false::L.2,[]⟩::R.1.map (CutBlock.lift true),true::R.2)

theorem intervalIntegrable_piecewise_real (s : Set ℝ) [DecidablePred (· ∈ s)]
    (f g : ℝ → ℝ) (l r : ℝ) (hs : MeasurableSet s)
    (hf : IntervalIntegrable f volume l r) (hg : IntervalIntegrable g volume l r) :
    IntervalIntegrable (s.piecewise f g) volume l r :=
  ⟨Integrable.piecewise hs hf.1.integrableOn hg.1.integrableOn,
    Integrable.piecewise hs hf.2.integrableOn hg.2.integrableOn⟩

/-- Every finite-cut-state observable with integrable scalar branches is
integrable. The proof follows the literal finite tree and its threshold
comparisons, so no regularity of an arbitrary optimization oracle is used. -/
theorem cut_state_interval_integrable (T : ScheduleTree) (B l r : ℝ)
    (F : CutState → ℝ → ℝ) (hF : ∀ s,IntervalIntegrable (F s) volume l r) :
    IntervalIntegrable (fun y => F (cutState T (B+Real.exp y)) y) volume l r := by
  classical
  induction T generalizing F with
  | leaf xs => exact hF ([],[])
  | node left q right ihL ihR =>
    let G : CutState → ℝ → ℝ := fun L y => F (joinCutState L (cutState right (B+Real.exp y))) y
    have hG : ∀ L,IntervalIntegrable (G L) volume l r := by
      intro L
      exact ihR (fun R y => F (joinCutState L R) y) (fun R => hF (joinCutState L R))
    have hselected := ihL G hG
    have hs : MeasurableSet {y : ℝ | B+Real.exp y<q} :=
      (isOpen_lt (continuous_const.add Real.continuous_exp) continuous_const).measurableSet
    have hh := intervalIntegrable_piecewise_real {y : ℝ | B+Real.exp y<q}
      (fun y => G (cutState left (B+Real.exp y)) y) (F ([],[])) l r hs hselected (hF ([],[]))
    convert hh using 1
    ext y
    by_cases hq : B+Real.exp y<q
    · simp only [cutState,cutBlocks,rightmostFrontier,if_pos hq,Set.piecewise,Set.mem_setOf_eq,if_pos hq]
      rfl
    · simp only [cutState,cutBlocks,rightmostFrontier,if_neg hq,Set.piecewise,Set.mem_setOf_eq,if_neg hq]

end
end SilverAudit.Tiles
