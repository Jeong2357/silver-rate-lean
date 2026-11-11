-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighAffineData
import Mathlib.LinearAlgebra.Matrix.Rank

namespace SilverAudit.HighAffine
open scoped BigOperators
open SilverAudit.High
set_option maxHeartbeats 0
noncomputable section

def realA : Matrix (Fin 25) (Fin 43) ℝ := fun i j => (A i j).real
def realMinor : Matrix (Fin 25) (Fin 25) ℝ := realA.submatrix id columns
def realInverse : Matrix (Fin 25) (Fin 25) ℝ := fun i j => (inverse i j).real

theorem coefficients_match (i : Fin 25) (j : Fin 43) : A i j = coefficient i j := by
  fin_cases i
  · exact coefficient_row_0 j
  · exact coefficient_row_1 j
  · exact coefficient_row_2 j
  · exact coefficient_row_3 j
  · exact coefficient_row_4 j
  · exact coefficient_row_5 j
  · exact coefficient_row_6 j
  · exact coefficient_row_7 j
  · exact coefficient_row_8 j
  · exact coefficient_row_9 j
  · exact coefficient_row_10 j
  · exact coefficient_row_11 j
  · exact coefficient_row_12 j
  · exact coefficient_row_13 j
  · exact coefficient_row_14 j
  · exact coefficient_row_15 j
  · exact coefficient_row_16 j
  · exact coefficient_row_17 j
  · exact coefficient_row_18 j
  · exact coefficient_row_19 j
  · exact coefficient_row_20 j
  · exact coefficient_row_21 j
  · exact coefficient_row_22 j
  · exact coefficient_row_23 j
  · exact coefficient_row_24 j

theorem minor_mul_inverse : realMinor * realInverse = 1 := by
  ext i j
  have h : Q2.sum 25 (fun k => A i (columns k) * inverse k j) = (if i = j then 1 else 0) := by
    fin_cases i
    · exact inverse_row_0 j
    · exact inverse_row_1 j
    · exact inverse_row_2 j
    · exact inverse_row_3 j
    · exact inverse_row_4 j
    · exact inverse_row_5 j
    · exact inverse_row_6 j
    · exact inverse_row_7 j
    · exact inverse_row_8 j
    · exact inverse_row_9 j
    · exact inverse_row_10 j
    · exact inverse_row_11 j
    · exact inverse_row_12 j
    · exact inverse_row_13 j
    · exact inverse_row_14 j
    · exact inverse_row_15 j
    · exact inverse_row_16 j
    · exact inverse_row_17 j
    · exact inverse_row_18 j
    · exact inverse_row_19 j
    · exact inverse_row_20 j
    · exact inverse_row_21 j
    · exact inverse_row_22 j
    · exact inverse_row_23 j
    · exact inverse_row_24 j
  have hr := congrArg Q2.real h
  simpa only [Q2.real_sum, Q2.real_mul, apply_ite Q2.real, Q2.real_one, Q2.real_zero,
    Matrix.mul_apply, Matrix.one_apply, realMinor, realA, realInverse, Matrix.submatrix_apply, id_eq] using hr

theorem minor_isUnit : IsUnit realMinor := by
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  exact Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨realInverse, minor_mul_inverse⟩

theorem reference_affine_rank : realA.rank = 25 := by
  apply le_antisymm (Matrix.rank_le_height realA)
  have h := Matrix.rank_submatrix_le realA id columns
  have hm := Matrix.rank_of_isUnit realMinor minor_isUnit
  change realMinor.rank ≤ realA.rank at h
  simpa only [hm, Fintype.card_fin] using h

theorem real_dual_coefficients (k : Fin 43) :
    (∑ i : Fin 23, (weights i).real * realA i.castSucc.castSucc k) +
      D.real * realA 23 k = (objective k).real := by
  simpa only [Q2.real_add, Q2.real_sum, Q2.real_mul, realA] using congrArg Q2.real (dual_coefficients k)

def rowAction (ξ : Fin 43 → ℝ) (i : Fin 25) : ℝ := ∑ k, realA i k * ξ k
def objectiveAction (ξ : Fin 43 → ℝ) : ℝ := ∑ k, (objective k).real * ξ k

theorem reference_dual_identity (ξ : Fin 43 → ℝ) :
    (∑ i : Fin 23, (weights i).real * rowAction ξ i.castSucc.castSucc) +
      D.real * (rowAction ξ 23 - 1) - (objectiveAction ξ - D.real) = 0 := by
  have h : (∑ i : Fin 23, (weights i).real * rowAction ξ i.castSucc.castSucc) +
      D.real * rowAction ξ 23 = objectiveAction ξ := by
    simp only [rowAction, objectiveAction, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.sum_mul, ← add_mul, real_dual_coefficients]
  linear_combination h

theorem real_weights_positive (i : Fin 23) : 0 < (weights i).real :=
  Q2.real_pos_of_lower_pos _ (weights_positive i)

end
end SilverAudit.HighAffine
