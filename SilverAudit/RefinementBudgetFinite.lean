-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ArcMismatch

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 2600000

def gapRefinementBudget : List (List ℝ) → ℝ → ℝ → ℝ
  | [],_,_ => 0
  | gap::rest,B,Λ => gapRefinementDefect gap (terminalPadding rest Λ)+
      arcMismatch (prefixMax gap) B (terminalPadding rest Λ)+gapRefinementBudget rest B Λ

theorem gapRefinementBudget_nonneg (gaps : List (List ℝ)) (B Λ : ℝ) (hΛ : 0 ≤ Λ) :
    0 ≤ gapRefinementBudget gaps B Λ := by
  induction gaps with
  | nil => rfl
  | cons gap rest ih =>
    exact add_nonneg (add_nonneg (gapRefinementDefect_nonneg gap _ (terminalPadding_nonnegative rest Λ hΛ))
      (arcMismatch_nonneg _ _ _)) ih

theorem gapRefinementBudget_ofFn (k : ℕ) (gaps : Fin k → List ℝ) (tail : List ℝ) (B Λ : ℝ) :
    gapRefinementBudget (List.ofFn gaps++[tail]) B Λ=
      (∑ i : Fin k,(gapRefinementDefect (gaps i) 0+arcMismatch (prefixMax (gaps i)) B 0))+
        gapRefinementDefect tail Λ+arcMismatch (prefixMax tail) B Λ := by
  induction k with
  | zero => simp [gapRefinementBudget,terminalPadding]
  | succ k ih =>
    rw [List.ofFn_succ,List.cons_append,gapRefinementBudget]
    have ht : terminalPadding (List.ofFn (fun i => gaps i.succ)++[tail]) Λ=0 := by
      unfold terminalPadding
      rw [if_neg (List.append_ne_nil_of_right_ne_nil _ (by simp))]
    rw [ht,ih,Fin.sum_univ_succ]
    ring

/-- Complete finite refinement budget on the literal gap/checkpoint data. -/
theorem refinement_budget_finite (k : ℕ) (gaps : Fin k → List ℝ) (b : Fin k → ℝ) (tail : List ℝ)
    (B Λ δ : ℝ) (hB : 2 ≤ B) (hΛ : 2 ≤ Λ) (hb : ∀ i,B < b i) (hδ : 0 ≤ δ)
    (hphi : ∀ v : ℝ,0 ≤ v → ArcCost.phi v ≤ (1+δ)*(v+B))
    (herror : Problem.worstCase (Glue.mixedSchedule k gaps b tail) ≤ ENNReal.ofReal (1/(2*Λ))) :
    gapRefinementBudget (List.ofFn gaps++[tail]) B Λ ≤
      Real.log ((prefixMax tail+B+Λ)*(∏ i : Fin k,(prefixMax (gaps i)+B))/(∏ i : Fin k,(b i-B)))-
        Real.log Λ+δ*((k : ℝ)+1) := by
  have hD := gap_refinement_defect_budget k gaps b tail Λ hΛ
    (fun i => lt_of_le_of_lt hB (hb i)) herror
  have hA := padded_phi_mismatch_bound k (fun i => prefixMax (gaps i)) b (prefixMax tail) B Λ δ
    (fun i => prefixMax_nonneg _) (prefixMax_nonneg _) hB (by linarith) hb hδ hphi
  rw [gapRefinementBudget_ofFn,Finset.sum_add_distrib]
  linarith

def rankRefinementBudget (n : ℕ) (h : Fin n → ℝ) (K : ℕ) (B Λ : ℝ) : ℝ :=
  gapRefinementBudget (cutGapLists n h (rankMask n h K) []) B Λ

def effectiveRefinementBudget (n : ℕ) (h : Fin n → ℝ) (B Λ y : ℝ) : ℝ :=
  rankRefinementBudget n h (effectiveRankCount n h B y) B Λ

/-- The finite budget instantiated at the actual signed threshold cut. -/
theorem rank_refinement_budget (n K : ℕ) (h : Fin n → ℝ) (θ B Λ δ : ℝ)
    (hB : 2 ≤ B) (hθ : B < θ) (hΛ : 2 ≤ Λ) (hδ : 0 ≤ δ)
    (hT : ThresholdPrefix n h θ K)
    (hphi : ∀ v : ℝ,0 ≤ v → ArcCost.phi v ≤ (1+δ)*(v+B))
    (herror : Problem.worstCase (List.ofFn h) ≤ ENNReal.ofReal (1/(2*Λ))) :
    rankRefinementBudget n h K B Λ ≤ rankPaddedLog n h K B Λ-Real.log Λ+δ*((K : ℝ)+1) := by
  have hbig : ∀ i : Fin n,i.val<K → 2 < rankedValue n h i :=
    fun i hi => lt_of_le_of_lt hB (hθ.trans_le (hT.selected_ge i hi))
  have he := rankMask_eligible n K h hbig
  let S := markedSchedule n h (rankMask n h K) he []
  have hcount : S.count=K := (rank_cut_mass n K h hT.length_le hbig).1
  have hsteps : ∀ i : Fin S.count,B < S.steps i := by
    intro i
    have hm0 : S.steps i ∈ List.ofFn S.steps := List.mem_ofFn.mpr ⟨i,rfl⟩
    have hm : S.steps i ∈ selectedSteps n h (rankMask n h K) :=
      Eq.mp (congrArg (fun l : List ℝ => S.steps i ∈ l) S.selected_eq) hm0
    obtain ⟨j,hj,hval⟩ := (selectedSteps_mem_iff n h _ (S.steps i)).mp hm
    rw [← hval]
    have hri : ((rankOrder n h).symm j).val<K := by simpa [rankMask] using hj
    have hval' := hθ.trans_le (hT.selected_ge ((rankOrder n h).symm j) hri)
    simp only [rankedValue,Equiv.apply_symm_apply] at hval'
    rcases lt_max_iff.mp hval' with hh | hh
    · exact hh
    · linarith
  have hf := refinement_budget_finite S.count S.gaps S.steps S.tail B Λ δ hB hΛ hsteps hδ hphi
    (by simpa only [S.schedule_eq,List.nil_append] using herror)
  have hg := markedSchedule_gaps n h (rankMask n h K) he []
  have hl := cutLog_eq_view n h (rankMask n h K) he B Λ
  change List.ofFn S.gaps++[S.tail]=_ at hg
  change cutLog n h (rankMask n h K) B Λ=_ at hl
  rw [hg,← hl,hcount] at hf
  exact hf

end
end SilverAudit.Bands
