-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.MarkedRefinement

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 2400000

theorem markedCutCost_positive (xs : List (ℝ × Bool)) (he : MarkedEligible xs)
    (acc : List ℝ) (Λ : ℝ) (hΛ : 0 ≤ Λ) : 0 < markedCutCost xs acc Λ := by
  induction xs generalizing acc with
  | nil => exact ArcCost.phi_positive _ (add_nonneg (prefixMax_nonneg _) hΛ)
  | cons step rest ih =>
    obtain ⟨q,b⟩ := step
    have ht : MarkedEligible rest := fun step hm hb => he step (List.mem_cons_of_mem _ hm) hb
    cases b
    · exact ih ht (acc++[q])
    · have hq : 2 < q := he (q,true) (by simp) rfl
      exact mul_pos (div_pos (ArcCost.phi_positive _ (prefixMax_nonneg _)) (by linarith)) (ih ht [])

def signedMarking (xs : List ℝ) (mask : Fin xs.length → Bool) : List (ℝ × Bool) :=
  List.ofFn (fun i => (xs[i.val],mask i))

theorem signedMarking_raw (xs : List ℝ) (mask : Fin xs.length → Bool) :
    (signedMarking xs mask).map Prod.fst=xs := by
  simp only [signedMarking,List.map_ofFn,Function.comp_def]
  exact List.ofFn_getElem

theorem signedMarking_eligible (xs : List ℝ) (mask : Fin xs.length → Bool)
    (he : Eligible xs.length (fun i => xs[i.val]) mask) : MarkedEligible (signedMarking xs mask) := by
  intro step hm hb
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
  exact he i hb

def signedEligibleMasks (xs : List ℝ) : Finset (Fin xs.length → Bool) := by
  classical
  exact Finset.univ.filter (fun mask => Eligible xs.length (fun i => xs[i.val]) mask)

theorem signedEligibleMasks_nonempty (xs : List ℝ) : (signedEligibleMasks xs).Nonempty := by
  classical
  refine ⟨(fun _ => false),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  intro i hi
  simp at hi

def signedGapMinimum (xs : List ℝ) (Λ : ℝ) : ℝ :=
  (signedEligibleMasks xs).inf' (signedEligibleMasks_nonempty xs) (fun mask => markedCutCost (signedMarking xs mask) [] Λ)

theorem signedGapMinimum_attained (xs : List ℝ) (Λ : ℝ) :
    ∃ mask : Fin xs.length → Bool,Eligible xs.length (fun i => xs[i.val]) mask ∧
      markedCutCost (signedMarking xs mask) [] Λ=signedGapMinimum xs Λ := by
  classical
  obtain ⟨mask,hm,heq⟩ := Finset.exists_mem_eq_inf' (signedEligibleMasks_nonempty xs)
    (fun mask => markedCutCost (signedMarking xs mask) [] Λ)
  exact ⟨mask,(Finset.mem_filter.mp hm).2,heq.symm⟩

def minimizingSignedMarking (xs : List ℝ) (Λ : ℝ) : List (ℝ × Bool) :=
  signedMarking xs (Classical.choose (signedGapMinimum_attained xs Λ))

theorem minimizingSignedMarking_raw (xs : List ℝ) (Λ : ℝ) :
    (minimizingSignedMarking xs Λ).map Prod.fst=xs := signedMarking_raw xs _

theorem minimizingSignedMarking_eligible (xs : List ℝ) (Λ : ℝ) :
    MarkedEligible (minimizingSignedMarking xs Λ) :=
  signedMarking_eligible xs _ (Classical.choose_spec (signedGapMinimum_attained xs Λ)).1

theorem minimizingSignedMarking_cost (xs : List ℝ) (Λ : ℝ) :
    markedCutCost (minimizingSignedMarking xs Λ) [] Λ=signedGapMinimum xs Λ :=
  (Classical.choose_spec (signedGapMinimum_attained xs Λ)).2

theorem signedGapMinimum_positive (xs : List ℝ) (Λ : ℝ) (hΛ : 0 ≤ Λ) : 0 < signedGapMinimum xs Λ := by
  rw [← minimizingSignedMarking_cost]
  exact markedCutCost_positive _ (minimizingSignedMarking_eligible xs Λ) [] Λ hΛ

theorem signedGapMinimum_le_empty (xs : List ℝ) (Λ : ℝ) :
    signedGapMinimum xs Λ ≤ ArcCost.phi (prefixMax xs+Λ) := by
  classical
  have hm : (fun _ : Fin xs.length => false) ∈ signedEligibleMasks xs := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i hi => by simp at hi⟩
  have hh := Finset.inf'_le (fun mask => markedCutCost (signedMarking xs mask) [] Λ) hm
  change signedGapMinimum xs Λ ≤ _ at hh
  have heq : signedMarking xs (fun _ => false)=markSteps xs false := by
    have hxs : List.ofFn (fun i : Fin xs.length => xs[i.val])=xs := List.ofFn_getElem
    have hh := congrArg (List.map (fun q : ℝ => (q,false))) hxs
    simpa only [List.map_ofFn,Function.comp_def,signedMarking,markSteps] using hh
  rw [heq,markedCutCost_unselected,List.nil_append] at hh
  exact hh

end
end SilverAudit.Bands
