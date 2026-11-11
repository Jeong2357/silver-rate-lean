-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighVariationData
import SilverAudit.HighCoordinates

namespace SilverAudit.HighVariation
open scoped BigOperators
open Matrix
open SilverAudit.HighAffine
set_option maxHeartbeats 0
noncomputable section

def realTangent : Matrix (Fin 43) (Fin 7) ℝ := fun i j => (tangent i j).real
def realResponse : Matrix (Fin 7) (Fin 7) ℝ := fun i j => (response i j).real
def realResponseInverse : Matrix (Fin 7) (Fin 7) ℝ := fun i j => (responseInverse i j).real
def gammaRow (i : Fin 7) : Fin 16 := ⟨i.val+1, by omega⟩
def realLinearized : Matrix (Fin 7) (Fin 43) ℝ := fun i j => (linearized (gammaRow i) j).real

theorem tangent_in_kernel : realA * realTangent = 0 := by
  ext i j
  have h : Q2.sum 43 (fun k => A i k * tangent k j) = 0 := by
    fin_cases i
    · exact tangent_kernel_0 j
    · exact tangent_kernel_1 j
    · exact tangent_kernel_2 j
    · exact tangent_kernel_3 j
    · exact tangent_kernel_4 j
    · exact tangent_kernel_5 j
    · exact tangent_kernel_6 j
    · exact tangent_kernel_7 j
    · exact tangent_kernel_8 j
    · exact tangent_kernel_9 j
    · exact tangent_kernel_10 j
    · exact tangent_kernel_11 j
    · exact tangent_kernel_12 j
    · exact tangent_kernel_13 j
    · exact tangent_kernel_14 j
    · exact tangent_kernel_15 j
    · exact tangent_kernel_16 j
    · exact tangent_kernel_17 j
    · exact tangent_kernel_18 j
    · exact tangent_kernel_19 j
    · exact tangent_kernel_20 j
    · exact tangent_kernel_21 j
    · exact tangent_kernel_22 j
    · exact tangent_kernel_23 j
    · exact tangent_kernel_24 j
  simpa only [Matrix.mul_apply, Matrix.zero_apply, Q2.real_sum, Q2.real_mul,
    Q2.real_zero, realA, realTangent] using congrArg Q2.real h

theorem tangent_response : realLinearized * realTangent = realResponse := by
  ext i j
  have h : Q2.sum 43 (fun k => linearized (gammaRow i) k * tangent k j) = response i j := by
    fin_cases i
    · exact response_row_0 j
    · exact response_row_1 j
    · exact response_row_2 j
    · exact response_row_3 j
    · exact response_row_4 j
    · exact response_row_5 j
    · exact response_row_6 j
  simpa only [Matrix.mul_apply, Q2.real_sum, Q2.real_mul,
    realLinearized, realTangent, realResponse] using congrArg Q2.real h

theorem response_mul_inverse : realResponse * realResponseInverse = 1 := by
  ext i j
  have h : Q2.sum 7 (fun k => response i k * responseInverse k j) = (if i = j then 1 else 0) := by
    fin_cases i
    · exact response_inverse_0 j
    · exact response_inverse_1 j
    · exact response_inverse_2 j
    · exact response_inverse_3 j
    · exact response_inverse_4 j
    · exact response_inverse_5 j
    · exact response_inverse_6 j
  simpa only [Matrix.mul_apply, Matrix.one_apply, Q2.real_sum, Q2.real_mul,
    apply_ite Q2.real, Q2.real_one, Q2.real_zero, realResponse, realResponseInverse] using congrArg Q2.real h

theorem response_isUnit : IsUnit realResponse := by
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  exact Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨realResponseInverse, response_mul_inverse⟩

theorem response_rank : realResponse.rank = 7 := by
  simpa using Matrix.rank_of_isUnit realResponse response_isUnit

/-- Every prescribed vector of seven first variations is attained inside the affine nullspace. -/
theorem linearized_surjective_on_kernel (v : Fin 7 → ℝ) :
    ∃ ζ : Fin 43 → ℝ, realA *ᵥ ζ = 0 ∧ realLinearized *ᵥ ζ = v := by
  refine ⟨realTangent *ᵥ (realResponseInverse *ᵥ v), ?_, ?_⟩
  · rw [Matrix.mulVec_mulVec, tangent_in_kernel, Matrix.zero_mulVec]
  · rw [Matrix.mulVec_mulVec, tangent_response, Matrix.mulVec_mulVec,
      response_mul_inverse, Matrix.one_mulVec]

theorem real_reference_variation (a : Fin 16) :
    (∑ k, (linearized a k).real * (xi0 k).real) + (constant a).real = (publishedVariation a).real := by
  have h : Q2.sum 43 (fun k => linearized a k * xi0 k) + constant a = publishedVariation a := by
    fin_cases a
    · exact reference_variation_0
    · exact reference_variation_1
    · exact reference_variation_2
    · exact reference_variation_3
    · exact reference_variation_4
    · exact reference_variation_5
    · exact reference_variation_6
    · exact reference_variation_7
    · exact reference_variation_8
    · exact reference_variation_9
    · exact reference_variation_10
    · exact reference_variation_11
    · exact reference_variation_12
    · exact reference_variation_13
    · exact reference_variation_14
    · exact reference_variation_15
  simpa only [Q2.real_add, Q2.real_sum, Q2.real_mul] using congrArg Q2.real h

end
end SilverAudit.HighVariation
