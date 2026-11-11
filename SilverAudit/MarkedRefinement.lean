-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.MarkedCutFloor

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 2400000

/-- Independent marked refinements of all chronological gaps, retaining every
coarse checkpoint. -/
def refinedMarkedSchedule : (k : ℕ) → (Fin k → List (ℝ × Bool)) → (Fin k → ℝ) → List (ℝ × Bool) → List (ℝ × Bool)
  | 0,_,_,tail => tail
  | k+1,gaps,b,tail => gaps 0++(b 0,true)::refinedMarkedSchedule k (fun i => gaps i.succ) (fun i => b i.succ) tail

theorem refinedMarkedSchedule_raw (k : ℕ) (gaps : Fin k → List (ℝ × Bool)) (b : Fin k → ℝ)
    (tail : List (ℝ × Bool)) :
    (refinedMarkedSchedule k gaps b tail).map Prod.fst=
      Glue.mixedSchedule k (fun i => (gaps i).map Prod.fst) b (tail.map Prod.fst) := by
  induction k with
  | zero => simp [refinedMarkedSchedule,Glue.mixedSchedule]
  | succ k ih =>
    rw [refinedMarkedSchedule,List.map_append,List.map_cons,ih]
    have hh := mixedSchedule_cons k (fun i => (gaps i.succ).map Prod.fst) (fun i => b i.succ)
      ((gaps 0).map Prod.fst) (tail.map Prod.fst) (b 0)
    have hg : Fin.cons ((gaps 0).map Prod.fst) (fun i => (gaps i.succ).map Prod.fst)=
        (fun i => (gaps i).map Prod.fst) := by ext i; induction i using Fin.cases <;> rfl
    have hb : Fin.cons (b 0) (fun i => b i.succ)=b := by ext i; induction i using Fin.cases <;> rfl
    rw [hg,hb] at hh
    exact hh.symm

theorem refinedMarkedSchedule_eligible (k : ℕ) (gaps : Fin k → List (ℝ × Bool)) (b : Fin k → ℝ)
    (tail : List (ℝ × Bool)) (hg : ∀ i,MarkedEligible (gaps i)) (hb : ∀ i,2 < b i)
    (ht : MarkedEligible tail) : MarkedEligible (refinedMarkedSchedule k gaps b tail) := by
  induction k with
  | zero => exact ht
  | succ k ih =>
    exact (hg 0).append (MarkedEligible.cons (hb 0) (ih (fun i => gaps i.succ) (fun i => b i.succ)
      (fun i => hg i.succ) (fun i => hb i.succ)))

/-- Exact factorization into the actual independently refined gap costs. -/
theorem refinedMarkedSchedule_cost (k : ℕ) (gaps : Fin k → List (ℝ × Bool)) (b : Fin k → ℝ)
    (tail : List (ℝ × Bool)) (Λ : ℝ) :
    markedCutCost (refinedMarkedSchedule k gaps b tail) [] Λ=
      (∏ i : Fin k,(markedCutCost (gaps i) [] 0/(b i-2)))*markedCutCost tail [] Λ := by
  induction k with
  | zero => simp [refinedMarkedSchedule]
  | succ k ih =>
    rw [refinedMarkedSchedule,markedCutCost_append_selected,ih,Fin.prod_univ_succ]
    ring

/-- The proved actual GD floor applies to every gapwise refinement. -/
theorem independent_refinement_floor (k : ℕ) (gaps : Fin k → List (ℝ × Bool)) (b : Fin k → ℝ)
    (tail : List (ℝ × Bool)) (Λ : ℝ) (hΛ : 2 ≤ Λ)
    (hg : ∀ i,MarkedEligible (gaps i)) (hb : ∀ i,2 < b i) (ht : MarkedEligible tail)
    (herror : Problem.worstCase (Glue.mixedSchedule k (fun i => (gaps i).map Prod.fst) b (tail.map Prod.fst)) ≤
      ENNReal.ofReal (1/(2*Λ))) :
    Λ ≤ (∏ i : Fin k,(markedCutCost (gaps i) [] 0/(b i-2)))*markedCutCost tail [] Λ := by
  have hf := markedCutCost_floor (refinedMarkedSchedule k gaps b tail) Λ hΛ
    (refinedMarkedSchedule_eligible k gaps b tail hg hb ht) (by rw [refinedMarkedSchedule_raw]; exact herror)
  rw [refinedMarkedSchedule_cost] at hf
  exact hf

end
end SilverAudit.Bands
