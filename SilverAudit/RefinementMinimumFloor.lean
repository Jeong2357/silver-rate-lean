-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.SignedGapMinimum

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 2400000

/-- Minimizers in all literal signed gaps form an eligible refinement of the
original schedule, and hence obey the actual mixed-cost lower floor. -/
theorem gap_minima_floor (k : ℕ) (gaps : Fin k → List ℝ) (b : Fin k → ℝ) (tail : List ℝ)
    (Λ : ℝ) (hΛ : 2 ≤ Λ) (hb : ∀ i,2 < b i)
    (herror : Problem.worstCase (Glue.mixedSchedule k gaps b tail) ≤ ENNReal.ofReal (1/(2*Λ))) :
    Λ ≤ (∏ i : Fin k,(signedGapMinimum (gaps i) 0/(b i-2)))*signedGapMinimum tail Λ := by
  have hf := independent_refinement_floor k (fun i => minimizingSignedMarking (gaps i) 0) b
    (minimizingSignedMarking tail Λ) Λ hΛ (fun i => minimizingSignedMarking_eligible _ _) hb
    (minimizingSignedMarking_eligible _ _) (by
      simpa only [minimizingSignedMarking_raw] using herror)
  simpa only [minimizingSignedMarking_cost] using hf

def gapRefinementDefect (xs : List ℝ) (Λ : ℝ) : ℝ :=
  Real.log (ArcCost.phi (prefixMax xs+Λ)/signedGapMinimum xs Λ)

theorem gapRefinementDefect_nonneg (xs : List ℝ) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    0 ≤ gapRefinementDefect xs Λ :=
  Real.log_nonneg ((one_le_div (signedGapMinimum_positive xs Λ hΛ)).mpr (signedGapMinimum_le_empty xs Λ))

/-- Logarithmic refinement-defect budget, with the global lower floor obtained
from actual minimizing signed refinements rather than postulated. -/
theorem gap_refinement_defect_budget (k : ℕ) (gaps : Fin k → List ℝ) (b : Fin k → ℝ) (tail : List ℝ)
    (Λ : ℝ) (hΛ : 2 ≤ Λ) (hb : ∀ i,2 < b i)
    (herror : Problem.worstCase (Glue.mixedSchedule k gaps b tail) ≤ ENNReal.ofReal (1/(2*Λ))) :
    (∑ i : Fin k,gapRefinementDefect (gaps i) 0)+gapRefinementDefect tail Λ ≤
      Real.log (Glue.mixedQ k (fun i => prefixMax (gaps i)) b Λ (prefixMax tail))-Real.log Λ := by
  let mins : Fin k → ℝ := fun i => signedGapMinimum (gaps i) 0
  let φs : Fin k → ℝ := fun i => ArcCost.phi (prefixMax (gaps i))
  let ds : Fin k → ℝ := fun i => b i-2
  have hm : ∀ i,0 < mins i := fun i => signedGapMinimum_positive _ 0 le_rfl
  have hf : ∀ i,0 < φs i := fun i => ArcCost.phi_positive _ (prefixMax_nonneg _)
  have hd : ∀ i,0 < ds i := by intro i; dsimp [ds]; linarith [hb i]
  have ht := signedGapMinimum_positive tail Λ (by linarith : 0 ≤ Λ)
  have hφt := ArcCost.phi_positive (prefixMax tail+Λ) (by linarith [prefixMax_nonneg tail])
  have hpad : 0 < Λ := by linarith
  have hfloor := gap_minima_floor k gaps b tail Λ hΛ hb herror
  have hlog := Real.log_le_log hpad hfloor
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

end
end SilverAudit.Bands
