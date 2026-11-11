-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighConstraintSemantics
import SilverAudit.HighContinuation

namespace SilverAudit.HighNeighborhood
open HighParameters HighAffine Matrix
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem position_last (θ : Param) : position θ 7 = fun j => gap θ 7 * gradient θ 7 j := by
  funext j
  have hn (k : Fin 7) : ¬ (7 : Fin 8).val ≤ k.val := by change ¬7 ≤ k.val; omega
  simp only [position, hn, ↓reduceIte, Finset.sum_const_zero, add_zero]

theorem endpoint_last (θ : Param) : endpoint θ 7 1 = 0 := by
  funext j
  simp only [endpoint, position_last, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, sub_self]
  rfl

def comparisonIndex (j : Fin 8) : Fin 12 := ⟨j.val+1, by omega⟩

theorem comparison_lookup (θ : Param) (ξ : Coordinates) (i j : Fin 8) (e : Fin 2) :
    endpointResidual θ ξ i e (comparisonIndex j) =
      plane θ ξ i (endpoint θ i e) - plane θ ξ j (endpoint θ i e) := by
  fin_cases j <;> rfl

theorem all_offsets_zero (θ : Param) (ξ : Coordinates) (ha : AffineConditions θ ξ) (i : Fin 8) :
    offset ξ i = 0 := by
  by_cases hi : i.val < 7
  · exact ha.1 ⟨i.val,hi⟩
  · simp [offset,hi]

theorem inner_zero_right (ξ : Coordinates) (u : Vector) : inner ξ u 0 = 0 := by
  simp [inner]

theorem inner_sub_right (ξ : Coordinates) (u v w : Vector) :
    inner ξ u (fun j => v j-w j) = inner ξ u v - inner ξ u w := by
  simp only [inner, mul_sub, Finset.sum_sub_distrib]

theorem inner_smul_right (ξ : Coordinates) (u v : Vector) (c : ℝ) :
    inner ξ u (fun j => c*v j) = c * inner ξ u v := by
  simp only [inner, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem inner_comm (ξ : Coordinates) (u v : Vector) : inner ξ u v = inner ξ v u := by
  unfold inner
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [HighVariation.gramOf_symmetric ξ j i]
  ring

theorem plane_zero (θ : Param) (ξ : Coordinates) (ha : AffineConditions θ ξ) (i : Fin 8) :
    plane θ ξ i 0 = 0 := by
  simp only [plane, inner_zero_right, all_offsets_zero θ ξ ha, sub_self]

theorem endpointResidual_last (θ : Param) (ξ : Coordinates) (ha : AffineConditions θ ξ) (j : Fin 12) :
    endpointResidual θ ξ 7 1 j = 0 := by
  fin_cases j <;> simp [endpointResidual, endpoint_last, plane_zero θ ξ ha, inner_zero_right]

theorem suffixResidual_last (θ : Param) (ξ : Coordinates) (ha : AffineConditions θ ξ) :
    suffixResidual θ ξ 7 1 = 0 := by
  simp only [suffixResidual, endpoint_last, plane_zero θ ξ ha, inner_zero_right, zero_div, add_zero]

theorem source_boundary (θ : Param) (ξ : Coordinates) (ha : AffineConditions θ ξ) :
    endpointResidual θ ξ 0 0 9 = θ 15 * inner ξ Y (gradient θ 0) := by
  change -inner ξ Y (fun j => position θ 0 j - θ 15 * gradient θ 0 j) = _
  rw [inner_sub_right, inner_smul_right, inner_comm ξ Y (position θ 0), ha.2.2.2]
  ring

theorem target_boundary (θ : Param) (ξ : Coordinates) (ha : AffineConditions θ ξ) :
    endpointResidual θ ξ 7 0 10 = 0 := by
  have hg : inner ξ (position θ 0) (gradient θ 7) = 0 := by
    change inner ξ (position θ 0) (fun j => -(rq/θ 5) * Y j) = 0
    rw [inner_smul_right, ha.2.2.2, mul_zero]
  change inner ξ (position θ 0) (fun j => position θ 7 j - θ 15 * gradient θ 7 j) = 0
  rw [position_last, inner_sub_right, inner_smul_right, inner_smul_right, hg]
  ring

theorem structural_cases : ∀ i e j,
    High.structuralZero i e j = true →
    (i = 7 ∧ e = 1) ∨ j.val = i.val+1 ∨
    (e = 1 ∧ ∃ r : Fin 16, (pair r).1 = i ∧ j.val = (pair r).2.val+1) ∨
    (i = 0 ∧ e = 0 ∧ j = 9) ∨ (i = 7 ∧ e = 0 ∧ j = 10) := by decide +kernel

theorem all_endpoint_nonnegative (θ : Param) (ξ : Coordinates)
    (ha : AffineConditions θ ξ) (hs : StrictGood θ ξ)
    (hμ : 0 ≤ θ 15) (hY : 0 ≤ inner ξ Y (gradient θ 0)) (i : Fin 8) (e : Fin 2) (j : Fin 12) :
    0 ≤ endpointResidual θ ξ i e j := by
  by_cases hz : High.structuralZero i e j = false
  · exact (hs (.inr (.inl ⟨(i,e,j),hz⟩))).le
  · have ht : High.structuralZero i e j = true := by
      cases h : High.structuralZero i e j <;> simp_all
    rcases structural_cases i e j ht with ⟨rfl,rfl⟩ | hj | ⟨rfl,r,hi,hj⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · rw [endpointResidual_last θ ξ ha]
    · have he : j = comparisonIndex i := Fin.ext hj
      rw [he, comparison_lookup, sub_self]
    · have he : j = comparisonIndex (pair r).2 := Fin.ext hj
      rw [he, comparison_lookup, ← hi, ha.2.1 r, sub_self]
    · rw [source_boundary θ ξ ha]
      exact mul_nonneg hμ hY
    · rw [target_boundary θ ξ ha]

theorem all_suffix_nonnegative (θ : Param) (ξ : Coordinates)
    (ha : AffineConditions θ ξ) (hs : StrictGood θ ξ) (i : Fin 8) (e : Fin 2) :
    0 ≤ suffixResidual θ ξ i e := by
  by_cases h : (i,e) = (7,1)
  · have hi : i = 7 := congrArg Prod.fst h
    have he : e = 1 := congrArg Prod.snd h
    rw [hi,he,suffixResidual_last θ ξ ha]
  · exact (hs (.inr (.inr ⟨(i,e),h⟩))).le

end
end SilverAudit.HighNeighborhood
