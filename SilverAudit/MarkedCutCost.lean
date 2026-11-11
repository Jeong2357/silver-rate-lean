-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.NegativeMassLemma

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 2400000

/-- The signed chronological cut cost with an explicit initial gap prefix. -/
def markedCutCost : List (ℝ × Bool) → List ℝ → ℝ → ℝ
  | [],acc,Λ => ArcCost.phi (prefixMax acc+Λ)
  | (q,b)::rest,acc,Λ => if b then
      ArcCost.phi (prefixMax acc)/(q-2)*markedCutCost rest [] Λ
    else markedCutCost rest (acc++[q]) Λ

def markSteps (xs : List ℝ) (b : Bool) : List (ℝ × Bool) := xs.map (fun q => (q,b))

theorem markedCutCost_unselected (xs acc : List ℝ) (Λ : ℝ) :
    markedCutCost (markSteps xs false) acc Λ=ArcCost.phi (prefixMax (acc++xs)+Λ) := by
  induction xs generalizing acc with
  | nil => simp [markSteps,markedCutCost]
  | cons x xs ih =>
    change markedCutCost (markSteps xs false) (acc++[x]) Λ=_
    rw [ih]
    simp only [List.append_assoc,List.singleton_append]

/-- A selected checkpoint separates arbitrary signed refinements of its two
sides, with their actual terminal parameters. -/
theorem markedCutCost_append_selected (left right : List (ℝ × Bool)) (acc : List ℝ) (q Λ : ℝ) :
    markedCutCost (left++(q,true)::right) acc Λ=
      markedCutCost left acc 0/(q-2)*markedCutCost right [] Λ := by
  induction left generalizing acc with
  | nil => simp only [List.nil_append,markedCutCost,if_true,add_zero]
  | cons step left ih =>
    obtain ⟨x,b⟩ := step
    cases b
    · simpa only [List.cons_append,markedCutCost,Bool.false_eq_true,if_false] using ih (acc++[x])
    · simp only [List.cons_append,markedCutCost,if_true]
      rw [ih]
      ring

def markedPhiProduct : List (List ℝ) → ℝ → ℝ
  | [],_ => 1
  | [gap],Λ => ArcCost.phi (prefixMax gap+Λ)
  | gap::next::rest,Λ => ArcCost.phi (prefixMax gap)*markedPhiProduct (next::rest) Λ

theorem markedPhiProduct_eq (gaps : List (List ℝ)) (Λ : ℝ) :
    markedPhiProduct gaps Λ=((paddedGapMasses gaps 0 Λ).map ArcCost.phi).prod := by
  induction gaps with
  | nil => rfl
  | cons gap rest ih =>
    cases rest with
    | nil => simp [markedPhiProduct,paddedGapMasses]
    | cons next rest =>
      rw [markedPhiProduct,ih]
      conv_rhs => rw [paddedGapMasses_head]
      simp only [terminalPadding,List.cons_ne_nil,if_false,add_zero,List.map_cons,List.prod_cons]

theorem markedCutCost_ofFn (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (acc : List ℝ) (Λ : ℝ) :
    markedCutCost (List.ofFn (fun i => (h i,mask i))) acc Λ=
      markedPhiProduct (cutGapLists n h mask acc) Λ/
        ((selectedSteps n h mask).map (fun q => q-2)).prod := by
  induction n generalizing acc with
  | zero => simp [markedCutCost,markedPhiProduct,cutGapLists,selectedSteps]
  | succ n ih =>
    rw [List.ofFn_succ]
    by_cases hm : mask 0=true
    · simp only [markedCutCost,hm,if_true,cutGapLists,selectedSteps,List.map_cons,List.prod_cons]
      rw [ih]
      have hne := cutGapLists_nonempty n (fun i => h i.succ) (fun i => mask i.succ) []
      obtain ⟨first,rest,hgap⟩ := List.exists_cons_of_ne_nil hne
      rw [hgap,markedPhiProduct,← hgap]
      rw [div_mul_div_comm]
    · simp only [markedCutCost,hm,Bool.false_eq_true,if_false,cutGapLists,selectedSteps]
      exact ih _ _ (acc++[h 0])

theorem markedCutCost_actual (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (Λ : ℝ) :
    markedCutCost (List.ofFn (fun i => (h i,mask i))) [] Λ=cutPhiCost n h mask Λ := by
  rw [markedCutCost_ofFn,markedPhiProduct_eq]
  rfl

end
end SilverAudit.Bands
