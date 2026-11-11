-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CartesianFrontierBudget

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 2800000

/-- Any eligible chronological marking is represented among the actual finite
Boolean cuts minimized in signedGapMinimum. -/
theorem marked_exists_mask (xs : List (ℝ × Bool)) (he : MarkedEligible xs) :
    ∃ mask : Fin (xs.map Prod.fst).length → Bool,
      signedMarking (xs.map Prod.fst) mask=xs ∧
      Eligible (xs.map Prod.fst).length (fun i => (xs.map Prod.fst)[i.val]) mask := by
  induction xs with
  | nil => exact ⟨(fun i => Fin.elim0 i),rfl,fun i => Fin.elim0 i⟩
  | cons step xs ih =>
    obtain ⟨q,b⟩ := step
    have ht : MarkedEligible xs := fun step hm hs => he step (List.mem_cons_of_mem _ hm) hs
    obtain ⟨mask,hm,hel⟩ := ih ht
    refine ⟨Fin.cons b mask,?_,?_⟩
    · simp only [signedMarking,List.map_cons,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,List.getElem_cons_zero,List.getElem_cons_succ]
      exact congrArg (List.cons (q,b)) hm
    · apply (eligible_succ _ _ _).mpr
      exact ⟨fun hb => he (q,b) (by simp) hb,hel⟩

theorem signedGapMinimum_le_marked (xs : List (ℝ × Bool)) (he : MarkedEligible xs) (Λ : ℝ) :
    signedGapMinimum (xs.map Prod.fst) Λ ≤ markedCutCost xs [] Λ := by
  classical
  obtain ⟨mask,hm,hel⟩ := marked_exists_mask xs he
  have hmem : mask ∈ signedEligibleMasks (xs.map Prod.fst) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hel⟩
  have hmin := Finset.inf'_le (fun mask => markedCutCost (signedMarking (xs.map Prod.fst) mask) [] Λ) hmem
  change signedGapMinimum (xs.map Prod.fst) Λ ≤ _ at hmin
  rw [hm] at hmin
  exact hmin

/-- Selecting the actual pivot inside a signed gap is an admissible refinement. -/
theorem signedGapMinimum_le_single (L R : List ℝ) (q Λ : ℝ) (hq : 2 < q) :
    signedGapMinimum (L++q::R) Λ ≤ ArcCost.phi (prefixMax L)/(q-2)*ArcCost.phi (prefixMax R+Λ) := by
  let marked := markSteps L false++(q,true)::markSteps R false
  have he : MarkedEligible marked := (markedEligible_unselected L).append
    (MarkedEligible.cons hq (markedEligible_unselected R))
  have hraw : marked.map Prod.fst=L++q::R := by simp [marked,markSteps,List.map_map,Function.comp_def]
  have hcost : markedCutCost marked [] Λ=ArcCost.phi (prefixMax L)/(q-2)*ArcCost.phi (prefixMax R+Λ) := by
    rw [markedCutCost_append_selected,markedCutCost_unselected,markedCutCost_unselected]
    simp only [List.nil_append,add_zero]
  have hh := signedGapMinimum_le_marked marked he Λ
  rw [hraw,hcost] at hh
  exact hh

end
end SilverAudit.Bands
