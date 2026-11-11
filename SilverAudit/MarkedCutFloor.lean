-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.MarkedCutCost

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 2200000

def MarkedEligible (xs : List (ℝ × Bool)) : Prop := ∀ step ∈ xs,step.2=true → 2 < step.1

theorem markedCutCost_floor (xs : List (ℝ × Bool)) (Λ : ℝ) (hΛ : 2 ≤ Λ)
    (he : MarkedEligible xs)
    (herror : Problem.worstCase (xs.map Prod.fst) ≤ ENNReal.ofReal (1/(2*Λ))) :
    Λ ≤ markedCutCost xs [] Λ := by
  let n := xs.length
  let h : Fin n → ℝ := fun i => xs[i.val].1
  let mask : Fin n → Bool := fun i => xs[i.val].2
  have hmarks : List.ofFn (fun i : Fin n => (h i,mask i))=xs := by
    change List.ofFn (fun i : Fin xs.length => (xs[i.val].1,xs[i.val].2))=xs
    simpa only [Prod.eta] using List.ofFn_getElem (xs := xs)
  have hraw : List.ofFn h=xs.map Prod.fst := by
    have hh := congrArg (List.map Prod.fst) hmarks
    simpa only [List.map_ofFn,Function.comp_def] using hh
  have heligible : Eligible n h mask := by
    intro i hi
    have hmem : xs[i.val] ∈ xs := List.getElem_mem i.isLt
    exact he _ hmem hi
  have hf := small_error_signed_cut_floor n h mask heligible Λ hΛ (by rw [hraw]; exact herror)
  rw [← markedCutCost_actual n h mask Λ,hmarks] at hf
  exact hf

theorem MarkedEligible.append {xs ys : List (ℝ × Bool)}
    (hx : MarkedEligible xs) (hy : MarkedEligible ys) : MarkedEligible (xs++ys) := by
  intro step hstep hs
  rcases List.mem_append.mp hstep with hh | hh
  · exact hx step hh hs
  · exact hy step hh hs

theorem MarkedEligible.cons {xs : List (ℝ × Bool)} {q : ℝ} (hq : 2 < q)
    (hx : MarkedEligible xs) : MarkedEligible ((q,true)::xs) := by
  intro step hstep hs
  rcases List.mem_cons.mp hstep with hh | hh
  · cases hh
    exact hq
  · exact hx step hh hs

theorem markedEligible_unselected (xs : List ℝ) : MarkedEligible (markSteps xs false) := by
  intro step hmem hs
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hmem
  simp at hs

end
end SilverAudit.Bands
