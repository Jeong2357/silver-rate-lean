-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ScheduleCutFloor

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 3000000

/-- The independently constructed refinement uses only a proved simultaneous
cut floor. This interface covers both signed and positive-mass refinements. -/
theorem independent_refinement_floor_of_floor (k : ℕ) (gaps : Fin k → List (ℝ × Bool))
    (b : Fin k → ℝ) (tail : List (ℝ × Bool)) (Λ : ℝ)
    (hg : ∀ i,MarkedEligible (gaps i)) (hb : ∀ i,2 < b i) (ht : MarkedEligible tail)
    (hfloor : ScheduleCutFloor (Glue.mixedSchedule k (fun i => (gaps i).map Prod.fst) b (tail.map Prod.fst)) Λ) :
    Λ ≤ (∏ i : Fin k,(markedCutCost (gaps i) [] 0/(b i-2)))*markedCutCost tail [] Λ := by
  have hh := hfloor.marked (refinedMarkedSchedule k gaps b tail) (refinedMarkedSchedule_raw k gaps b tail)
    (refinedMarkedSchedule_eligible k gaps b tail hg hb ht)
  rw [refinedMarkedSchedule_cost] at hh
  exact hh

theorem gap_minima_floor_of_floor (k : ℕ) (gaps : Fin k → List ℝ) (b : Fin k → ℝ) (tail : List ℝ)
    (Λ : ℝ) (hb : ∀ i,2 < b i) (hfloor : ScheduleCutFloor (Glue.mixedSchedule k gaps b tail) Λ) :
    Λ ≤ (∏ i : Fin k,(signedGapMinimum (gaps i) 0/(b i-2)))*signedGapMinimum tail Λ := by
  have hf := independent_refinement_floor_of_floor k (fun i => minimizingSignedMarking (gaps i) 0) b
    (minimizingSignedMarking tail Λ) Λ (fun i => minimizingSignedMarking_eligible _ _) hb
    (minimizingSignedMarking_eligible _ _) (by simpa only [minimizingSignedMarking_raw] using hfloor)
  simpa only [minimizingSignedMarking_cost] using hf

theorem gap_refinement_defect_budget_of_floor (k : ℕ) (gaps : Fin k → List ℝ) (b : Fin k → ℝ) (tail : List ℝ)
    (Λ : ℝ) (hΛ : 0 < Λ) (hb : ∀ i,2 < b i)
    (hfloor : ScheduleCutFloor (Glue.mixedSchedule k gaps b tail) Λ) :
    (∑ i : Fin k,gapRefinementDefect (gaps i) 0)+gapRefinementDefect tail Λ ≤
      Real.log (Glue.mixedQ k (fun i => prefixMax (gaps i)) b Λ (prefixMax tail))-Real.log Λ := by
  let mins : Fin k → ℝ := fun i => signedGapMinimum (gaps i) 0
  let φs : Fin k → ℝ := fun i => ArcCost.phi (prefixMax (gaps i))
  let ds : Fin k → ℝ := fun i => b i-2
  have hm : ∀ i,0 < mins i := fun i => signedGapMinimum_positive _ 0 le_rfl
  have hf : ∀ i,0 < φs i := fun i => ArcCost.phi_positive _ (prefixMax_nonneg _)
  have hd : ∀ i,0 < ds i := by intro i; dsimp [ds]; linarith [hb i]
  have ht := signedGapMinimum_positive tail Λ hΛ.le
  have hφt := ArcCost.phi_positive (prefixMax tail+Λ) (add_nonneg (prefixMax_nonneg tail) hΛ.le)
  have hcost := gap_minima_floor_of_floor k gaps b tail Λ hb hfloor
  have hlog := Real.log_le_log hΛ hcost
  have hprod : 0 < (∏ i : Fin k,(mins i/ds i)) := Finset.prod_pos (fun i hi => div_pos (hm i) (hd i))
  rw [Real.log_mul hprod.ne' ht.ne',Real.log_prod (fun i hi => (div_pos (hm i) (hd i)).ne')] at hlog
  have hlogq : Real.log (Glue.mixedQ k (fun i => prefixMax (gaps i)) b Λ (prefixMax tail))=
      Real.log (ArcCost.phi (prefixMax tail+Λ))+(∑ i : Fin k,Real.log (φs i/ds i)) := by
    unfold Glue.mixedQ
    rw [add_comm Λ (prefixMax tail),Real.log_mul hφt.ne']
    · rw [Real.log_prod (fun i hi => (div_pos (hf i) (hd i)).ne')]
    · exact (Finset.prod_pos (fun i hi => div_pos (hf i) (hd i))).ne'
  rw [hlogq]
  have hdefects : (∑ i : Fin k,gapRefinementDefect (gaps i) 0)=
      (∑ i : Fin k,Real.log (φs i/ds i))-(∑ i : Fin k,Real.log (mins i/ds i)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    unfold gapRefinementDefect
    simp only [add_zero]
    rw [Real.log_div (hf i).ne' (hm i).ne',Real.log_div (hf i).ne' (hd i).ne',
      Real.log_div (hm i).ne' (hd i).ne']
    ring
  rw [hdefects]
  unfold gapRefinementDefect
  rw [Real.log_div hφt.ne' ht.ne']
  linarith

theorem refinement_budget_finite_of_floor (k : ℕ) (gaps : Fin k → List ℝ) (b : Fin k → ℝ) (tail : List ℝ)
    (B Λ δ : ℝ) (hB : 2 ≤ B) (hΛ : 0 < Λ) (hb : ∀ i,B < b i) (hδ : 0 ≤ δ)
    (hphi : ∀ v : ℝ,0 ≤ v → ArcCost.phi v ≤ (1+δ)*(v+B))
    (hfloor : ScheduleCutFloor (Glue.mixedSchedule k gaps b tail) Λ) :
    gapRefinementBudget (List.ofFn gaps++[tail]) B Λ ≤
      Real.log ((prefixMax tail+B+Λ)*(∏ i : Fin k,(prefixMax (gaps i)+B))/(∏ i : Fin k,(b i-B)))-
        Real.log Λ+δ*((k : ℝ)+1) := by
  have hD := gap_refinement_defect_budget_of_floor k gaps b tail Λ hΛ
    (fun i => lt_of_le_of_lt hB (hb i)) hfloor
  have hA := padded_phi_mismatch_bound k (fun i => prefixMax (gaps i)) b (prefixMax tail) B Λ δ
    (fun i => prefixMax_nonneg _) (prefixMax_nonneg _) hB hΛ.le hb hδ hphi
  rw [gapRefinementBudget_ofFn,Finset.sum_add_distrib]
  linarith

end
end SilverAudit.Bands
