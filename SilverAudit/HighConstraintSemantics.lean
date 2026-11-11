-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighResiduals

namespace SilverAudit.HighNeighborhood
open HighParameters HighAffine Matrix
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem bilinear_action_real (u v : Vector) (ξ : Coordinates) :
    (∑ k : Fin 36, HighParameters.bilinearCoeff u v k * ξ (k.castAdd 7)) = inner ξ u v := by
  simp [HighParameters.bilinearCoeff, upper, inner, gramOf, Fin.sum_univ_succ]
  ring

theorem lifted_bilinear_action (u v : Vector) (ξ : Coordinates) :
    (∑ k : Fin 43, (if h : k.val < 36 then HighParameters.bilinearCoeff u v ⟨k.val,h⟩ else 0) * ξ k) =
      inner ξ u v := by
  rw [Fin.sum_univ_add (a := 36) (b := 7)]
  simp only [Fin.val_castAdd, Fin.isLt, dite_true, Fin.val_natAdd]
  have hn (i : Fin 7) : ¬ 36 + i.val < 36 := by omega
  simp only [hn, dite_false, zero_mul, Finset.sum_const_zero, add_zero]
  exact bilinear_action_real u v ξ

theorem offset_action_real (ξ : Coordinates) (i : Fin 8) :
    (∑ k : Fin 43, (if k.val = 36+i.val then (1 : ℝ) else 0) * ξ k) = offset ξ i := by
  simpa only [apply_ite Q2.real, Q2.real_one, Q2.real_zero] using
    HighAffine.offset_coefficient_action ξ i

theorem active_coeff_decomposition (θ : Param) (r : Fin 16) (k : Fin 43) :
    HighParameters.activeCoeff θ r k =
      (if h : k.val < 36 then HighParameters.bilinearCoeff
        (fun j => gradient θ (pair r).1 j - gradient θ (pair r).2 j)
        (endpoint θ (pair r).1 1) ⟨k.val,h⟩ else 0) +
      ((if k.val = 36+(pair r).2.val then 1 else 0) -
       (if k.val = 36+(pair r).1.val then 1 else 0)) := by
  unfold HighParameters.activeCoeff
  by_cases hk : k.val < 36
  · have hi : k.val ≠ 36+(pair r).1.val := by omega
    have hj : k.val ≠ 36+(pair r).2.val := by omega
    simp [hk,hi,hj]
  · simp [hk]

theorem inner_sub_left (u v w : Vector) (ξ : Coordinates) :
    inner ξ (fun j => u j-v j) w = inner ξ u w - inner ξ v w := by
  simp only [inner, sub_mul, Finset.sum_sub_distrib]

theorem active_action_real (θ : Param) (ξ : Coordinates) (r : Fin 16) :
    (∑ k, HighParameters.activeCoeff θ r k * ξ k) =
      plane θ ξ (pair r).1 (endpoint θ (pair r).1 1) -
      plane θ ξ (pair r).2 (endpoint θ (pair r).1 1) := by
  simp only [active_coeff_decomposition, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [lifted_bilinear_action, offset_action_real, offset_action_real, inner_sub_left]
  dsimp [plane]
  ring

theorem coefficient_offset_row (θ : Param) (ξ : Coordinates) (i : Fin 7) :
    (coefficients θ *ᵥ ξ) ⟨i.val, by omega⟩ = offset ξ i.castSucc := by
  rw [← offset_action_real]
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro k _
  simp [coefficients, i.isLt]

theorem coefficient_active_row (θ : Param) (ξ : Coordinates) (r : Fin 16) :
    (coefficients θ *ᵥ ξ) ⟨7+r.val, by omega⟩ =
      plane θ ξ (pair r).1 (endpoint θ (pair r).1 1) -
      plane θ ξ (pair r).2 (endpoint θ (pair r).1 1) := by
  rw [← active_action_real]
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro k _
  simp [coefficients, show ¬7+r.val < 7 by omega, show 7+r.val < 23 by omega]

theorem coefficient_unit_row (θ : Param) (ξ : Coordinates) :
    (coefficients θ *ᵥ ξ) 23 = inner ξ Y Y := by
  rw [← lifted_bilinear_action]
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro k _
  simp [coefficients]
  rfl

theorem coefficient_orthogonal_row (θ : Param) (ξ : Coordinates) :
    (coefficients θ *ᵥ ξ) 24 = inner ξ (position θ 0) Y := by
  rw [← lifted_bilinear_action]
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro k _
  simp [coefficients]
  rfl

def AffineConditions (θ : Param) (ξ : Coordinates) : Prop :=
  (∀ i : Fin 7, offset ξ i.castSucc = 0) ∧
  (∀ r : Fin 16, plane θ ξ (pair r).1 (endpoint θ (pair r).1 1) =
    plane θ ξ (pair r).2 (endpoint θ (pair r).1 1)) ∧
  inner ξ Y Y = 1 ∧ inner ξ (position θ 0) Y = 0

theorem coefficients_imply_constraints (θ : Param) (ξ : Coordinates)
    (h : coefficients θ *ᵥ ξ = rhs) : AffineConditions θ ξ := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    have hi := congrFun h ⟨i.val, by omega⟩
    rw [coefficient_offset_row] at hi
    simpa [rhs, show (⟨i.val, by omega⟩ : Fin 25) ≠ 23 by intro h; have := congrArg Fin.val h; simp at this; omega] using hi
  · intro r
    have hr := congrFun h ⟨7+r.val, by omega⟩
    rw [coefficient_active_row] at hr
    have hn : (⟨7+r.val, by omega⟩ : Fin 25) ≠ 23 := by
      intro he
      have hv := congrArg Fin.val he
      change 7+r.val = 23 at hv
      omega
    simpa [rhs, hn, sub_eq_zero] using hr
  · have hi := congrFun h 23
    simpa only [coefficient_unit_row, rhs, ↓reduceIte] using hi
  · have hi := congrFun h 24
    simpa only [coefficient_orthogonal_row, rhs, show (24 : Fin 25) ≠ 23 by decide, ↓reduceIte] using hi

end
end SilverAudit.HighNeighborhood
