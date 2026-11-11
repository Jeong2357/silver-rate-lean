-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighAffine

namespace SilverAudit.HighAffine
open scoped BigOperators
open SilverAudit.High
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section

def gramOf (ξ : Fin 43 → ℝ) : Matrix (Fin 8) (Fin 8) ℝ := ![![ξ 0, ξ 1, ξ 2, ξ 3, ξ 4, ξ 5, ξ 6, ξ 7],
  ![ξ 1, ξ 8, ξ 9, ξ 10, ξ 11, ξ 12, ξ 13, ξ 14],
  ![ξ 2, ξ 9, ξ 15, ξ 16, ξ 17, ξ 18, ξ 19, ξ 20],
  ![ξ 3, ξ 10, ξ 16, ξ 21, ξ 22, ξ 23, ξ 24, ξ 25],
  ![ξ 4, ξ 11, ξ 17, ξ 22, ξ 26, ξ 27, ξ 28, ξ 29],
  ![ξ 5, ξ 12, ξ 18, ξ 23, ξ 27, ξ 30, ξ 31, ξ 32],
  ![ξ 6, ξ 13, ξ 19, ξ 24, ξ 28, ξ 31, ξ 33, ξ 34],
  ![ξ 7, ξ 14, ξ 20, ξ 25, ξ 29, ξ 32, ξ 34, ξ 35]]

def dotOf (u v : V) (ξ : Fin 43 → ℝ) : ℝ :=
  ∑ i, ∑ j, (u i).real * gramOf ξ i j * (v j).real

def coeffAction (u v : V) (ξ : Fin 43 → ℝ) : ℝ :=
  ∑ k : Fin 36, (bilinearCoeff u v k).real * ξ (k.castAdd 7)

theorem bilinear_action (u v : V) (ξ : Fin 43 → ℝ) : coeffAction u v ξ = dotOf u v ξ := by
  simp [coeffAction, dotOf, bilinearCoeff, upper, gramOf, Fin.sum_univ_succ]
  ring

def offset (ξ : Fin 43 → ℝ) (i : Fin 8) : ℝ :=
  if h : i.val < 7 then ξ ⟨36+i.val, by omega⟩ else 0

theorem lifted_coefficient_action (u v : V) (ξ : Fin 43 → ℝ) :
    (∑ k : Fin 43, (if h : k.val < 36 then
      bilinearCoeff u v ⟨k.val,h⟩ else (0 : Q2)).real * ξ k) = coeffAction u v ξ := by
  rw [Fin.sum_univ_add (a := 36) (b := 7)]
  simp [coeffAction]

theorem offset_coefficient_action (ξ : Fin 43 → ℝ) (i : Fin 8) :
    (∑ k : Fin 43, (if k.val = 36 + i.val then (1 : Q2) else 0).real * ξ k) =
      offset ξ i := by
  fin_cases i <;> simp [offset, Fin.sum_univ_succ]

theorem active_coefficient_decomposition (r : Fin 16) (k : Fin 43) :
    activeCoeff r k =
      (if h : k.val < 36 then
        bilinearCoeff (fun a => grad (pair r).1 a - grad (pair r).2 a)
          (z (pair r).1 1) ⟨k.val,h⟩ else 0) +
      ((if k.val = 36 + (pair r).2.val then 1 else 0) -
       (if k.val = 36 + (pair r).1.val then 1 else 0)) := by
  revert r k
  decide +kernel

theorem dotOf_sub_left (u v w : V) (ξ : Fin 43 → ℝ) :
    dotOf (fun i => u i - v i) w ξ = dotOf u w ξ - dotOf v w ξ := by
  simp only [dotOf, Q2.real_sub, sub_mul, Finset.sum_sub_distrib]

theorem active_action (r : Fin 16) (ξ : Fin 43 → ℝ) :
    (∑ k, (activeCoeff r k).real * ξ k) =
      (dotOf (grad (pair r).1) (z (pair r).1 1) ξ - offset ξ (pair r).1) -
      (dotOf (grad (pair r).2) (z (pair r).1 1) ξ - offset ξ (pair r).2) := by
  simp only [active_coefficient_decomposition, Q2.real_add, Q2.real_sub,
    add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [lifted_coefficient_action, offset_coefficient_action, offset_coefficient_action,
    bilinear_action, dotOf_sub_left]
  ring

theorem row_active_action (r : Fin 16) (ξ : Fin 43 → ℝ) :
    rowAction ξ ⟨7+r.val, by omega⟩ =
      (dotOf (grad (pair r).1) (z (pair r).1 1) ξ - offset ξ (pair r).1) -
      (dotOf (grad (pair r).2) (z (pair r).1 1) ξ - offset ξ (pair r).2) := by
  rw [← active_action]
  apply Finset.sum_congr rfl
  intro k _
  change (A _ k).real * ξ k = _
  rw [coefficients_match]
  congr 2
  simp [coefficient, show ¬ 7 + r.val < 7 by omega, show 7 + r.val < 23 by omega]

theorem row_offset_action (i : Fin 7) (ξ : Fin 43 → ℝ) :
    rowAction ξ ⟨i.val, by omega⟩ = offset ξ i.castSucc := by
  rw [← offset_coefficient_action]
  apply Finset.sum_congr rfl
  intro k _
  change (A _ k).real * ξ k = _
  rw [coefficients_match]
  simp [coefficient, i.isLt]

theorem row_unit_action (ξ : Fin 43 → ℝ) : rowAction ξ 23 = dotOf Y Y ξ := by
  rw [← bilinear_action, ← lifted_coefficient_action]
  apply Finset.sum_congr rfl
  intro k _
  change (A _ k).real * ξ k = _
  rw [coefficients_match]
  simp [coefficient]

theorem row_orthogonal_action (ξ : Fin 43 → ℝ) : rowAction ξ 24 = dotOf (x 0) Y ξ := by
  rw [← bilinear_action, ← lifted_coefficient_action]
  apply Finset.sum_congr rfl
  intro k _
  change (A _ k).real * ξ k = _
  rw [coefficients_match]
  simp [coefficient]

theorem objective_action (ξ : Fin 43 → ℝ) : objectiveAction ξ = dotOf (x 0) (x 0) ξ := by
  exact (lifted_coefficient_action _ _ _).trans (bilinear_action _ _ _)

end
end SilverAudit.HighAffine
