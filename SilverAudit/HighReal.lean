-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighReference
import SilverAudit.DiagonalDominance
import Mathlib.LinearAlgebra.Matrix.Block

namespace SilverAudit.High
open scoped BigOperators
set_option maxHeartbeats 0

noncomputable def realGram : Matrix (Fin 8) (Fin 8) ℝ := fun i j => (gram i j).real
noncomputable def realK : Matrix (Fin 8) (Fin 8) ℝ := fun i j => (K i j).real
noncomputable def realU : Matrix (Fin 8) (Fin 8) ℝ := fun i j => (U i j).real

theorem real_sum8 (f : Fin 8 → Q2) : (sum8 f).real = ∑ i, (f i).real := by
  simp [sum8, List.finRange_succ, Fin.sum_univ_succ]

theorem real_dot (a b : V) :
    (dot a b).real = ∑ i, ∑ j, (a i).real * realGram i j * (b j).real := by
  simp only [dot, real_sum8, Q2.real_mul, realGram]

theorem realGram_hermitian : realGram.IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, realGram]
  rw [gram_symmetric]

theorem realK_hermitian : realK.IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, realK]
  rw [K_symmetric]

theorem real_abs_le_bound (x : Q2) : |x.real| ≤ (absBound x : ℝ) := by
  have hlo := x.lower_le_real
  have hhi := x.real_le_upper
  change |x.real| ≤ ((max |x.lower| |x.upper| : ℚ) : ℝ)
  rw [Rat.cast_max, Rat.cast_abs, Rat.cast_abs]
  apply abs_le.mpr
  constructor
  · have := neg_abs_le (x.lower : ℝ)
    have := le_max_left |(x.lower : ℝ)| |(x.upper : ℝ)|
    linarith
  · exact hhi.trans ((le_abs_self _).trans (le_max_right _ _))

theorem margin_eq (i : Fin 8) :
    (diagonalMargin i : ℝ) = (K i i).lower -
      ∑ j ∈ Finset.univ.erase i, (absBound (K i j) : ℝ) := by
  simp only [diagonalMargin, Rat.cast_sub]
  congr 1
  let f : Fin 8 → ℚ := fun j => if j = i then 0 else absBound (K i j)
  have he : (List.finRange 8).foldr (fun j a => f j + a) 0 = ∑ j, f j := by
    calc
      _ = ((List.finRange 8).map f).sum := by
        rw [List.sum_eq_foldr, List.foldr_map]
      _ = ∑ j, f j := by
        change (List.ofFn f).sum = _
        exact List.sum_ofFn
  change (((List.finRange 8).foldr (fun j a => f j + a) 0 : ℚ) : ℝ) = _
  rw [he, Rat.cast_sum]
  rw [← Finset.sum_erase Finset.univ (a := i) (f := fun j => (f j : ℝ)) (by simp [f])]
  apply Finset.sum_congr rfl
  intro j hj
  simp [f, Finset.ne_of_mem_erase hj]

theorem realK_posDef : realK.PosDef := by
  apply posDef_of_diagonal_dominance realK realK_hermitian
  intro i
  have hp : 0 < (diagonalMargin i : ℝ) := by
    exact_mod_cast (gershgorin_certificate i).1
  rw [margin_eq] at hp
  have hlo := (K i i).lower_le_real
  have hsum : (∑ j ∈ Finset.univ.erase i, |realK i j|) ≤
      ∑ j ∈ Finset.univ.erase i, (absBound (K i j) : ℝ) := by
    apply Finset.sum_le_sum
    intro j _
    exact real_abs_le_bound _
  change _ < (K i i).real
  linarith

theorem realU_isUnit : IsUnit realU := by
  have hl : realU.IsLowerTriangular := by
    intro i j hij
    change (U i j).real = 0
    rw [U_lower i j hij, Q2.real_zero]
  have hd : realU.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular realU hl]
    have he : ∀ i, realU i i = 1 := by
      intro i
      change (U i i).real = 1
      rw [U_diagonal, Q2.real_one]
    simp [he]
  exact (Matrix.isUnit_iff_isUnit_det realU).mpr (hd ▸ isUnit_one)

theorem congruence : realK = realU * realGram * realU.transpose := by
  ext i j
  have h : K i j = dot (U i) (U j) := by
    fin_cases i
    · exact congruence_row_0 j
    · exact congruence_row_1 j
    · exact congruence_row_2 j
    · exact congruence_row_3 j
    · exact congruence_row_4 j
    · exact congruence_row_5 j
    · exact congruence_row_6 j
    · exact congruence_row_7 j
  change (K i j).real = _
  rw [h, real_dot]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, realU, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The actual real matrix printed in the paper is positive definite. -/
theorem reference_gram_posDef : realGram.PosDef := by
  apply (Matrix.IsUnit.posDef_star_right_conjugate_iff realU_isUnit).mp
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    ← congruence] using realK_posDef

theorem reference_slope_positive (i : Fin 7) (j : Fin 4) :
    0 < (slope i j).real := by
  apply Q2.real_pos_of_lower_pos
  fin_cases i
  · exact slope_row_0_positive j
  · exact slope_row_1_positive j
  · exact slope_row_2_positive j
  · exact slope_row_3_positive j
  · exact slope_row_4_positive j
  · exact slope_row_5_positive j
  · exact slope_row_6_positive j

theorem reference_endpoint_nonnegative (i : Fin 8) (e : Fin 2) (j : Fin 12) :
    0 ≤ (endpoint i e j).real := by
  apply Q2.real_nonneg_of_certificate
  fin_cases i <;> fin_cases e
  · exact endpoint_0_0_nonnegative j
  · exact endpoint_0_1_nonnegative j
  · exact endpoint_1_0_nonnegative j
  · exact endpoint_1_1_nonnegative j
  · exact endpoint_2_0_nonnegative j
  · exact endpoint_2_1_nonnegative j
  · exact endpoint_3_0_nonnegative j
  · exact endpoint_3_1_nonnegative j
  · exact endpoint_4_0_nonnegative j
  · exact endpoint_4_1_nonnegative j
  · exact endpoint_5_0_nonnegative j
  · exact endpoint_5_1_nonnegative j
  · exact endpoint_6_0_nonnegative j
  · exact endpoint_6_1_nonnegative j
  · exact endpoint_7_0_nonnegative j
  · exact endpoint_7_1_nonnegative j


end SilverAudit.High
