-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.SignedAbsoluteLemma

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 3200000

/-- Actual simultaneous floor for every eligible chronological cut. -/
def ScheduleCutFloor (xs : List ℝ) (Λ : ℝ) : Prop :=
  ∀ mask : Fin xs.length → Bool,Eligible xs.length (fun i => xs[i.val]) mask →
    Λ ≤ markedCutCost (signedMarking xs mask) [] Λ

theorem scheduleCutFloor_of_small_error (xs : List ℝ) (Λ : ℝ) (hΛ : 2 ≤ Λ)
    (herror : Problem.worstCase xs ≤ ENNReal.ofReal (1/(2*Λ))) : ScheduleCutFloor xs Λ := by
  intro mask he
  apply markedCutCost_floor _ Λ hΛ (signedMarking_eligible xs mask he)
  rw [signedMarking_raw]
  exact herror

/-- The marked positive-mass cost is exactly the already audited positive
chronological cut recursion, with no change to the signed GD schedule. -/
theorem marked_positive_cost_eq (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (acc : List ℝ) (Λ : ℝ) :
    markedCutCost (List.ofFn (fun i => (max (h i) 0,mask i))) (acc.map (fun x => max x 0)) Λ=
      realCutCost n (fun i => max (h i) 0) mask (positiveMass acc) Λ := by
  induction n generalizing acc with
  | zero => simp only [List.ofFn_zero,markedCutCost,realCutCost,prefixMax_positive_part]
  | succ n ih =>
    rw [List.ofFn_succ,markedCutCost,realCutCost]
    split_ifs
    · rw [prefixMax_positive_part]
      have hh := ih (fun i => h i.succ) (fun i => mask i.succ) []
      simpa only [List.map_nil,positiveMass,List.sum_nil] using
        congrArg (fun v => ArcCost.phi (positiveMass acc)/(max (h 0) 0-2)*v) hh
    · have hacc : acc.map (fun x => max x 0)++[max (h 0) 0]=(acc++[h 0]).map (fun x => max x 0) := by
        rw [List.map_append,List.map_singleton]
      rw [hacc,ih]
      simp only [positiveMass_append,positiveMass,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]

/-- Every positive-mass cut has the original signed schedule's mixed floor.
No small-error premise is imposed on the positive-part GD schedule. -/
theorem scheduleCutFloor_positive_part (xs : List ℝ) (Λ : ℝ) (hΛ : 2 ≤ Λ)
    (herror : Problem.worstCase xs ≤ ENNReal.ofReal (1/(2*Λ))) :
    ScheduleCutFloor (xs.map (fun q => max q 0)) Λ := by
  intro mask he
  let ys := xs.map (fun q => max q 0)
  let n := ys.length
  let h : Fin n → ℝ := fun i => xs[i.val]'(by simpa only [n,ys,List.length_map] using i.isLt)
  have hfn : List.ofFn h=xs := by
    apply List.ext_getElem
    · simp only [List.length_ofFn,n,ys,List.length_map]
    · intro i hi hj
      simp only [List.getElem_ofFn,h]
  have hel : Eligible n h mask := by
    intro i hi
    have hh : 2 < max (h i) 0 := by simpa only [ys,List.getElem_map,h] using he i hi
    rcases lt_max_iff.mp hh with hh | hh
    · exact hh
    · linarith
  have hfloor := small_error_cut_floor n h mask hel Λ hΛ (by rw [hfn]; exact herror)
  have hmark : signedMarking ys mask=List.ofFn (fun i : Fin n => (max (h i) 0,mask i)) := by
    unfold signedMarking
    congr 1
    funext i
    apply Prod.ext
    · simp only [ys,List.getElem_map,h]
    · rfl
  change Λ ≤ markedCutCost (signedMarking ys mask) [] Λ
  rw [hmark]
  have hcost := marked_positive_cost_eq n h mask [] Λ
  simp only [List.map_nil,positiveMass,List.map_nil,List.sum_nil] at hcost
  rw [hcost]
  exact hfloor

/-- The floor applies to every explicitly constructed eligible marking with
this original raw schedule. The finite representation is proved and transported. -/
theorem ScheduleCutFloor.marked {xs : List ℝ} {Λ : ℝ} (hf : ScheduleCutFloor xs Λ)
    (marked : List (ℝ × Bool)) (hraw : marked.map Prod.fst=xs) (he : MarkedEligible marked) :
    Λ ≤ markedCutCost marked [] Λ := by
  have hf' : ScheduleCutFloor (marked.map Prod.fst) Λ :=
    Eq.mp (congrArg (fun ys : List ℝ => ScheduleCutFloor ys Λ) hraw.symm) hf
  obtain ⟨mask,hm,hel⟩ := marked_exists_mask marked he
  have hh := hf' mask hel
  rw [hm] at hh
  exact hh

end
end SilverAudit.Bands
