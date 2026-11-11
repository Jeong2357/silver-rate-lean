-- SPDX-License-Identifier: GPL-3.0-only
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic

/-! The polynomial witness argument in bands.tex, lem:finite-horizons.
This proves a uniform positive bound for the scalar quadratic test family at
every fixed horizon. It does not prove the silver exponent lower bound. -/
namespace SilverAudit.FiniteHorizon
open scoped BigOperators
open Polynomial
noncomputable section

def node (n : ℕ) (i : Fin (n + 1)) : ℝ := 1 / 2 + (i : ℝ) / (2 * (n + 1 : ℝ))

theorem node_bounds (n : ℕ) (i : Fin (n + 1)) : 1 / 2 ≤ node n i ∧ node n i ≤ 1 := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hi : (i : ℝ) < n + 1 := by exact_mod_cast i.isLt
  have hiz : (0 : ℝ) ≤ i := by positivity
  dsimp [node]
  constructor
  · have : 0 ≤ (i : ℝ) / (2 * (n + 1)) := by positivity
    linarith
  · have : (i : ℝ) / (2 * (n + 1)) < 1 / 2 :=
      (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
    linarith

theorem node_injective (n : ℕ) : Function.Injective (node n) := by
  intro i j h
  have hn : (2 : ℝ) * (n + 1) ≠ 0 := by positivity
  have he : (i : ℝ) = j := by
    dsimp [node] at h
    exact (div_left_inj' hn).mp (add_left_cancel h)
  exact Fin.ext (by exact_mod_cast he)

noncomputable def weight (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  (Lagrange.basis Finset.univ (node n) i).eval 0

noncomputable def weightSum (n : ℕ) : ℝ := ∑ i, |weight n i|

theorem weight_sum_eq_one (n : ℕ) : ∑ i, weight n i = 1 := by
  have h := Lagrange.sum_basis (s := Finset.univ) (v := node n)
    (node_injective n).injOn Finset.univ_nonempty
  have hh := congrArg (Polynomial.eval (0 : ℝ)) h
  simpa [Polynomial.eval_finsetSum, weight] using hh

theorem weightSum_pos (n : ℕ) : 0 < weightSum n := by
  have h := Finset.abs_sum_le_sum_abs (s := Finset.univ) (f := weight n)
  rw [weight_sum_eq_one] at h
  norm_num at h
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) h

theorem evaluation_identity (n : ℕ) (P : ℝ[X]) (hd : P.natDegree ≤ n) (h0 : P.eval 0 = 1) :
    ∑ i, P.eval (node n i) * weight n i = 1 := by
  have hdeg : P.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hd)
  have hi := Lagrange.eq_interpolate (s := Finset.univ) (v := node n)
    (node_injective n).injOn hdeg
  have he := congrArg (Polynomial.eval (0 : ℝ)) hi
  simpa [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, weight, h0] using he.symm

theorem polynomial_witness (n : ℕ) (P : ℝ[X]) (hd : P.natDegree ≤ n) (h0 : P.eval 0 = 1) :
    ∃ i : Fin (n + 1), (1 / (2 * weightSum n ^ 2)) ≤ node n i * P.eval (node n i) ^ 2 := by
  classical
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : Fin (n + 1) => |P.eval (node n i)|)
  have hmax (j : Fin (n + 1)) : |P.eval (node n j)| ≤ |P.eval (node n i)| := by
    rw [← hi]
    exact Finset.le_sup' (fun i : Fin (n + 1) => |P.eval (node n i)|) (Finset.mem_univ j)
  have hone : (1 : ℝ) ≤ |P.eval (node n i)| * weightSum n := by
    calc
      1 = |∑ j, P.eval (node n j) * weight n j| := by rw [evaluation_identity n P hd h0]; norm_num
      _ ≤ ∑ j, |P.eval (node n j) * weight n j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |P.eval (node n i)| * |weight n j| := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hmax j) (abs_nonneg _)
      _ = |P.eval (node n i)| * weightSum n := by simp only [weightSum, Finset.mul_sum]
  have hW := weightSum_pos n
  have hab : 1 / weightSum n ≤ |P.eval (node n i)| := (div_le_iff₀ hW).mpr hone
  have hsq : (1 / weightSum n) ^ 2 ≤ P.eval (node n i) ^ 2 := by
    have hz : (0 : ℝ) ≤ 1 / weightSum n := by positivity
    nlinarith [sq_abs (P.eval (node n i))]
  refine ⟨i, ?_⟩
  have hn := (node_bounds n i).1
  calc
    1 / (2 * weightSum n ^ 2) = (1 / 2) * (1 / weightSum n) ^ 2 := by ring
    _ ≤ (1 / 2) * P.eval (node n i) ^ 2 := by linarith
    _ ≤ node n i * P.eval (node n i) ^ 2 := mul_le_mul_of_nonneg_right hn (sq_nonneg _)

def schedulePolynomial : List ℝ → ℝ[X]
  | [] => 1
  | h :: t => (1 - C h * X) * schedulePolynomial t

def quadraticTrajectory (s : ℝ) : List ℝ → ℝ
  | [] => 1
  | h :: t => (1 - s * h) * quadraticTrajectory s t

theorem schedulePolynomial_degree (h : List ℝ) : (schedulePolynomial h).natDegree ≤ h.length := by
  induction h with
  | nil => simp [schedulePolynomial]
  | cons a h ih =>
    calc
      _ ≤ (1 - C a * X : ℝ[X]).natDegree + (schedulePolynomial h).natDegree := natDegree_mul_le
      _ ≤ 1 + h.length := by
        apply add_le_add _ ih
        exact (natDegree_sub_le _ _).trans (max_le (by simp)
          (natDegree_mul_le.trans (by simp)))
      _ = (a :: h).length := by simp [Nat.add_comm]

theorem schedulePolynomial_zero (h : List ℝ) : (schedulePolynomial h).eval 0 = 1 := by
  induction h with
  | nil => simp [schedulePolynomial]
  | cons a h ih => simp [schedulePolynomial, ih]

theorem schedulePolynomial_eval (s : ℝ) (h : List ℝ) :
    (schedulePolynomial h).eval s = quadraticTrajectory s h := by
  induction h with
  | nil => simp [schedulePolynomial, quadraticTrajectory]
  | cons a h ih =>
    simp only [schedulePolynomial, quadraticTrajectory, eval_mul, eval_sub, eval_one, eval_C, eval_X, ih]
    ring

/-- No schedule-dependent hypotheses: the constant depends only on the horizon. -/
theorem finite_horizon_quadratic_bound (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ h : List ℝ, h.length = n →
      ∃ s : ℝ, 1 / 2 ≤ s ∧ s ≤ 1 ∧ c ≤ s * quadraticTrajectory s h ^ 2 := by
  have hW := weightSum_pos n
  refine ⟨1 / (2 * weightSum n ^ 2), by positivity, ?_⟩
  intro h hn
  have hd : (schedulePolynomial h).natDegree ≤ n := hn ▸ schedulePolynomial_degree h
  obtain ⟨i, hi⟩ := polynomial_witness n (schedulePolynomial h) hd (schedulePolynomial_zero h)
  refine ⟨node n i, (node_bounds n i).1, (node_bounds n i).2, ?_⟩
  simpa [schedulePolynomial_eval] using hi

end
end SilverAudit.FiniteHorizon
