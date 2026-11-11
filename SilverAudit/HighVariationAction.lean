-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighVariation

namespace SilverAudit.HighVariation
open SilverAudit.High SilverAudit.HighAffine
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0

theorem linearization_formula (a : Fin 16) (k : Fin 43) : linearized a k = linearFormula a k := by
  fin_cases a
  · exact linearization_0 k
  · exact linearization_1 k
  · exact linearization_2 k
  · exact linearization_3 k
  · exact linearization_4 k
  · exact linearization_5 k
  · exact linearization_6 k
  · exact linearization_7 k
  · exact linearization_8 k
  · exact linearization_9 k
  · exact linearization_10 k
  · exact linearization_11 k
  · exact linearization_12 k
  · exact linearization_13 k
  · exact linearization_14 k
  · exact linearization_15 k

def linearAction (a : Fin 16) (ξ : Fin 43 → ℝ) : ℝ := ∑ k, (linearized a k).real * ξ k

def variationExpression (a : Fin 16) (ξ : Fin 43 → ℝ) : ℝ :=
  (∑ r : Fin 16, (weights ⟨7+r.val, by omega⟩).real *
    (dotOf (fun j => dGrad a (pair r).1 j - dGrad a (pair r).2 j) (z (pair r).1 1) ξ +
     dotOf (fun j => grad (pair r).1 j - grad (pair r).2 j) (dEndpoint a (pair r).1) ξ)) -
    2 * dotOf (x 0) (dPosition a 0) ξ

theorem linear_action_formula (a : Fin 16) (ξ : Fin 43 → ℝ) :
    linearAction a ξ = variationExpression a ξ := by
  simp only [linearAction, linearization_formula, linearFormula]
  rw [Fin.sum_univ_add (a := 36) (b := 7)]
  simp only [Fin.val_castAdd, Fin.isLt, dite_true, Fin.val_natAdd]
  have hn (i : Fin 7) : ¬ 36 + i.val < 36 := by omega
  simp only [hn, dite_false, Q2.real_zero, zero_mul, Finset.sum_const_zero, add_zero,
    Q2.real_sub, Q2.real_sum, Q2.real_mul, Q2.real_add]
  have htwo : (⟨2,0⟩ : Q2).real = 2 := by norm_num [Q2.real]
  rw [htwo]
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [add_mul, mul_assoc]
  have combine (w : ℝ) (f g : Fin 36 → ℝ) :
      (∑ k, w * (f k + g k)) = w * ((∑ k, f k) + ∑ k, g k) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
  unfold variationExpression
  simp only [← bilinear_action]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  exact combine (weights ⟨7+r.val, by omega⟩).real
    (fun k => (bilinearCoeff (fun j => dGrad a (pair r).1 j - dGrad a (pair r).2 j)
      (z (pair r).1 1) k).real * ξ (k.castAdd 7))
    (fun k => (bilinearCoeff (fun j => grad (pair r).1 j - grad (pair r).2 j)
      (dEndpoint a (pair r).1) k).real * ξ (k.castAdd 7))
  all_goals
    rw [← Finset.mul_sum]
    rfl

end
end SilverAudit.HighVariation
