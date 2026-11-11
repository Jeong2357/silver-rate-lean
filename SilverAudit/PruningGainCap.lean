-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.PruningMarkings

namespace SilverAudit.Transport
open Bands SignedIntervals
noncomputable section
set_option maxHeartbeats 6000000

def pruningCount {T : ScheduleTree} (P : RecordPruning T) : ℕ :=
  match P with
  | .stop _ => 0
  | .split _ L R => pruningCount L+pruningCount R+1

def pruningGapLog {T : ScheduleTree} (P : RecordPruning T) (B Λ : ℝ) : ℝ :=
  match P with
  | .stop T => Real.log (prefixMax T.schedule+B+Λ)
  | .split q L R => pruningGapLog L B 0+pruningGapLog R B Λ-Real.log (q-B)

def pruningGainSum {T : ScheduleTree} (P : RecordPruning T) (B Λ : ℝ) : ℝ :=
  match P with
  | .stop _ => 0
  | @RecordPruning.split left right q L R =>
      (ScheduleTree.node left q right).splitGain [] B Λ+pruningGainSum L B 0+pruningGainSum R B Λ

def pruningPhiCost {T : ScheduleTree} (P : RecordPruning T) (Λ : ℝ) : ℝ := markedCutCost (pruningMarked P) [] Λ

theorem pruningPhiCost_positive {T : ScheduleTree} (P : RecordPruning T) (B Λ : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hp : PruningAbove P B) : 0<pruningPhiCost P Λ :=
  markedCutCost_positive _ (pruningMarked_eligible P B hB hp) [] Λ hΛ

theorem pruningPhiCost_split {left right : ScheduleTree} (q : ℝ) (L : RecordPruning left) (R : RecordPruning right) (Λ : ℝ) :
    pruningPhiCost (.split q L R) Λ=pruningPhiCost L 0/(q-2)*pruningPhiCost R Λ := by
  unfold pruningPhiCost
  rw [pruningMarked,markedCutCost_append_selected]

/-- Exact cancellation of all interior padded masses for every actual
finite pruning, retaining its original signed local gains. -/
theorem pruningGainSum_cancel {T : ScheduleTree} (P : RecordPruning T) (B Λ : ℝ)
    (hB : 0<B) (hΛ : 0 ≤ Λ) (hp : PruningAbove P B) :
    pruningGainSum P B Λ=Real.log (prefixMax T.schedule+B+Λ)-pruningGapLog P B Λ := by
  induction P generalizing Λ with
  | stop T => simp only [pruningGainSum,pruningGapLog,sub_self]
  | @split left right q L R ihL ihR =>
    have hg := split_gain_logs (prefixMax left.schedule+B) (prefixMax right.schedule+B+Λ) (q-B)
      (prefixMax (left.schedule++q::right.schedule)+B+Λ)
      (by linarith [prefixMax_nonneg left.schedule]) (by linarith [prefixMax_nonneg right.schedule])
      (sub_pos.mpr hp.1) (by linarith [prefixMax_nonneg (left.schedule++q::right.schedule)])
    rw [pruningGainSum,pruningGapLog,ihL 0 le_rfl hp.2.1,ihR Λ hΛ hp.2.2,ScheduleTree.splitGain_root,hg]
    simp only [ScheduleTree.schedule,add_zero]
    ring

theorem pruningPhiCost_log_bound {T : ScheduleTree} (P : RecordPruning T) (B Λ δ : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hδ : 0 ≤ δ) (hp : PruningAbove P B)
    (hphi : ∀ s : ℝ,0 ≤ s → ArcCost.phi s ≤ (1+δ)*(s+B)) :
    Real.log (pruningPhiCost P Λ) ≤ pruningGapLog P B Λ+δ*((pruningCount P : ℝ)+1) := by
  have hB0 : 0<B := by linarith
  have hδ1 : 0<1+δ := by linarith
  induction P generalizing Λ with
  | stop T =>
    have hM : 0<prefixMax T.schedule+B+Λ := by linarith [prefixMax_nonneg T.schedule]
    have hcost : pruningPhiCost (.stop T) Λ=ArcCost.phi (prefixMax T.schedule+Λ) := by
      simp only [pruningPhiCost,pruningMarked,markedCutCost_unselected,List.nil_append]
    have hbound : pruningPhiCost (.stop T) Λ ≤ (1+δ)*(prefixMax T.schedule+B+Λ) := by
      rw [hcost]
      have hh := hphi (prefixMax T.schedule+Λ) (add_nonneg (prefixMax_nonneg _) hΛ)
      convert hh using 1 <;> ring
    have hlog := Real.log_le_log (pruningPhiCost_positive (.stop T) B Λ hB hΛ True.intro) hbound
    rw [Real.log_mul hδ1.ne' hM.ne'] at hlog
    have hd := Real.log_le_sub_one_of_pos hδ1
    simp only [pruningGapLog,pruningCount,Nat.cast_zero,zero_add,mul_one]
    linarith only [hlog,hd]
  | @split left right q L R ihL ihR =>
    have hl := ihL 0 le_rfl hp.2.1
    have hr := ihR Λ hΛ hp.2.2
    have hq : 0<q-2 := by linarith [hp.1]
    have hqB : 0<q-B := sub_pos.mpr hp.1
    have hden := Real.log_le_log hqB (show q-B ≤ q-2 by linarith)
    have hL := pruningPhiCost_positive L B 0 hB le_rfl hp.2.1
    have hR := pruningPhiCost_positive R B Λ hB hΛ hp.2.2
    rw [pruningPhiCost_split,Real.log_mul (div_pos hL hq).ne' hR.ne',Real.log_div hL.ne' hq.ne']
    simp only [pruningGapLog,pruningCount,Nat.cast_add,Nat.cast_one]
    nlinarith only [hl,hr,hden]

def localRefinementBudget (T : ScheduleTree) (B Λ : ℝ) : ℝ :=
  gapRefinementDefect T.schedule Λ+arcMismatch (prefixMax T.schedule) B Λ

theorem localRefinementBudget_nonneg (T : ScheduleTree) (B Λ : ℝ) (hΛ : 0 ≤ Λ) : 0 ≤ localRefinementBudget T B Λ :=
  add_nonneg (gapRefinementDefect_nonneg _ Λ hΛ) (arcMismatch_nonneg _ _ _)

theorem root_log_minimum_bound (T : ScheduleTree) (B Λ : ℝ) (hB : 0<B) (hΛ : 0 ≤ Λ) :
    Real.log (prefixMax T.schedule+B+Λ)-Real.log (signedGapMinimum T.schedule Λ) ≤ localRefinementBudget T B Λ := by
  have hM : 0<prefixMax T.schedule+B+Λ := by linarith [prefixMax_nonneg T.schedule]
  have hφ := ArcCost.phi_positive (prefixMax T.schedule+Λ) (add_nonneg (prefixMax_nonneg _) hΛ)
  have hmin := signedGapMinimum_positive T.schedule Λ hΛ
  have hm := le_max_left (Real.log ((prefixMax T.schedule+B+Λ)/ArcCost.phi (prefixMax T.schedule+Λ))) 0
  rw [Real.log_div hM.ne' hφ.ne'] at hm
  unfold localRefinementBudget gapRefinementDefect arcMismatch
  rw [Real.log_div hφ.ne' hmin.ne',Real.log_div hM.ne' hφ.ne']
  linarith only [hm]

/-- Every nonempty ancestor-closed pruning is bounded by the literal
refinement defect plus arc mismatch after the per-vertex penalty.
Both the eligible minimum and the mass cancellation are actual. -/
theorem pruning_penalized_gain_cap {T : ScheduleTree} (P : RecordPruning T) (B Λ δ penalty : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hδ : 0 ≤ δ) (hpenalty : 2*δ ≤ penalty) (hp : PruningAbove P B)
    (hphi : ∀ s : ℝ,0 ≤ s → ArcCost.phi s ≤ (1+δ)*(s+B)) :
    pruningGainSum P B Λ-penalty*(pruningCount P : ℝ) ≤ localRefinementBudget T B Λ := by
  have hB0 : 0<B := by linarith
  cases P with
  | stop T =>
    simpa only [pruningGainSum,pruningCount,Nat.cast_zero,mul_zero,sub_zero] using localRefinementBudget_nonneg T B Λ hΛ
  | @split left right q L R =>
    let P : RecordPruning (.node left q right) := .split q L R
    have hmin := signedGapMinimum_le_pruning P B Λ hB hp
    have hlog := Real.log_le_log (signedGapMinimum_positive _ Λ hΛ) hmin
    change Real.log (signedGapMinimum (ScheduleTree.node left q right).schedule Λ) ≤ Real.log (pruningPhiCost P Λ) at hlog
    have hbound := pruningPhiCost_log_bound P B Λ δ hB hΛ hδ hp hphi
    have hgain := pruningGainSum_cancel P B Λ hB0 hΛ hp
    have hroot := root_log_minimum_bound (.node left q right) B Λ hB0 hΛ
    have hm : (1:ℝ) ≤ (pruningCount P : ℝ) := by
      exact_mod_cast (show 1 ≤ pruningCount P by dsimp only [P,pruningCount]; omega)
    have hd := mul_le_mul_of_nonneg_left hm hδ
    have hp' := mul_le_mul_of_nonneg_right hpenalty (Nat.cast_nonneg (pruningCount P) : (0:ℝ) ≤ pruningCount P)
    change pruningGainSum P B Λ-penalty*(pruningCount P : ℝ) ≤ _
    linarith only [hlog,hbound,hgain,hroot,hd,hp']

end
end SilverAudit.Transport
