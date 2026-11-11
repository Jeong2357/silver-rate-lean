-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighDerivative
import SilverAudit.HighReal
import Mathlib.Topology.Instances.Matrix

namespace SilverAudit.HighNeighborhood
open Matrix SilverAudit.HighAffine
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0

abbrev Coordinates := Fin 43 → ℝ
def reference : Coordinates := fun k => (HighVariation.xi0 k).real
def transformed (ξ : Coordinates) : Matrix (Fin 8) (Fin 8) ℝ :=
  High.realU * gramOf ξ * High.realU.transpose
def margin (ξ : Coordinates) (i : Fin 8) : ℝ :=
  transformed ξ i i - ∑ j ∈ Finset.univ.erase i, |transformed ξ i j|
def GramGood (ξ : Coordinates) : Prop := ∀ i, 0 < margin ξ i

theorem gram_reference : gramOf reference = High.realGram := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem transformed_reference : transformed reference = High.realK := by
  rw [transformed, gram_reference, ← High.congruence]

theorem gram_hermitian (ξ : Coordinates) : (gramOf ξ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial]
  exact HighVariation.gramOf_symmetric ξ j i

theorem transformed_hermitian (ξ : Coordinates) : (transformed ξ).IsHermitian := by
  change (High.realU * gramOf ξ * High.realU.transpose).conjTranspose = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (gram_hermitian ξ).eq]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
    Matrix.mul_assoc, transformed]

theorem GramGood_posDef (ξ : Coordinates) (h : GramGood ξ) : (gramOf ξ).PosDef := by
  have hp : (transformed ξ).PosDef := by
    apply SilverAudit.posDef_of_diagonal_dominance _ (transformed_hermitian ξ)
    intro i
    have hi := h i
    dsimp [margin] at hi
    linarith
  apply (Matrix.IsUnit.posDef_star_right_conjugate_iff High.realU_isUnit).mp
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    transformed] using hp

theorem reference_GramGood : GramGood reference := by
  intro i
  have hp : 0 < (High.diagonalMargin i : ℝ) := by
    exact_mod_cast (High.gershgorin_certificate i).1
  rw [High.margin_eq] at hp
  have hlo := (High.K i i).lower_le_real
  have hs : (∑ j ∈ Finset.univ.erase i, |High.realK i j|) ≤
      ∑ j ∈ Finset.univ.erase i, (High.absBound (High.K i j) : ℝ) := by
    apply Finset.sum_le_sum
    intro j _
    exact High.real_abs_le_bound _
  dsimp [margin]
  rw [transformed_reference]
  change 0 < (High.K i i).real - _
  linarith

theorem continuous_gramOf : Continuous (gramOf : Coordinates → Matrix (Fin 8) (Fin 8) ℝ) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> exact continuous_apply _

theorem continuous_transformed : Continuous transformed := by
  unfold transformed
  exact (continuous_const.matrix_mul continuous_gramOf).matrix_mul continuous_const

theorem continuous_margin (i : Fin 8) : Continuous (fun ξ => margin ξ i) := by
  have hc := continuous_transformed
  unfold margin
  fun_prop

theorem isOpen_GramGood : IsOpen {ξ : Coordinates | GramGood ξ} := by
  change IsOpen {ξ : Coordinates | ∀ i, 0 < margin ξ i}
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_margin i))

theorem eventually_GramGood : ∀ᶠ ξ in nhds reference, GramGood ξ :=
  isOpen_GramGood.mem_nhds reference_GramGood

theorem eventually_gram_posDef : ∀ᶠ ξ in nhds reference, (gramOf ξ).PosDef := by
  filter_upwards [eventually_GramGood] with ξ hξ
  exact GramGood_posDef ξ hξ

end
end SilverAudit.HighNeighborhood
