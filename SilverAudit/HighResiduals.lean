-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighParameters
import SilverAudit.HighGramNeighborhood

namespace SilverAudit.HighNeighborhood
open HighParameters HighAffine
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def inner (ξ : Coordinates) (u v : Vector) : ℝ :=
  ∑ i, ∑ j, u i * gramOf ξ i j * v j
def Y : Vector := fun j => (High.Y j).real
def H1 (θ : Param) : ℝ := θ 1 + θ 3
def H2 (θ : Param) : ℝ := θ 4 + θ 6
def plane (θ : Param) (ξ : Coordinates) (i : Fin 8) (v : Vector) : ℝ :=
  inner ξ (gradient θ i) v - offset ξ i
def slope (θ : Param) (ξ : Coordinates) (i : Fin 7) : Fin 4 → ℝ :=
  ![inner ξ Y (gradient θ i.castSucc) + 1/H2 θ,
    3/(7*H2 θ) - inner ξ Y (gradient θ i.castSucc),
    inner ξ (position θ 0) (gradient θ i.castSucc),
    11 * inner ξ (position θ 0) (position θ 0) / (10*H1 θ) -
      inner ξ (position θ 0) (gradient θ i.castSucc)]
def endpointResidual (θ : Param) (ξ : Coordinates) (i : Fin 8) (e : Fin 2) : Fin 12 → ℝ :=
  let z := endpoint θ i e
  let pi := plane θ ξ i z
  ![pi, pi - plane θ ξ 0 z, pi - plane θ ξ 1 z, pi - plane θ ξ 2 z,
    pi - plane θ ξ 3 z, pi - plane θ ξ 4 z, pi - plane θ ξ 5 z,
    pi - plane θ ξ 6 z, pi - plane θ ξ 7 z, -inner ξ Y z,
    inner ξ (position θ 0) z, pi - 3 * inner ξ (position θ 0) z / (7*H1 θ)]
def suffixResidual (θ : Param) (ξ : Coordinates) (i : Fin 8) (e : Fin 2) : ℝ :=
  plane θ ξ i (endpoint θ i e) + inner ξ Y (endpoint θ i e) / (12*rq*rq*H2 θ)

abbrev StrictEndpoint := {t : Fin 8 × Fin 2 × Fin 12 // High.structuralZero t.1 t.2.1 t.2.2 = false}
abbrev StrictSuffix := {t : Fin 8 × Fin 2 // t ≠ (7,1)}
abbrev ResidualIndex := (Fin 7 × Fin 4) ⊕ StrictEndpoint ⊕ StrictSuffix
def residual (θ : Param) (ξ : Coordinates) (i : ResidualIndex) : ℝ :=
  match i with
  | .inl ij => slope θ ξ ij.1 ij.2
  | .inr (.inl t) => endpointResidual θ ξ t.val.1 t.val.2.1 t.val.2.2
  | .inr (.inr t) => suffixResidual θ ξ t.val.1 t.val.2
def StrictGood (θ : Param) (ξ : Coordinates) : Prop := ∀ i, 0 < residual θ ξ i

theorem strict_residual_card : Fintype.card ResidualIndex = 190 := by decide +kernel

theorem real_numeral (n : ℕ) : (OfNat.ofNat n : Q2).real = (n : ℝ) := by
  change (Q2.rat (n : ℚ)).real = (n : ℝ)
  simp

@[simp] theorem real_two : (2 : Q2).real = 2 := Q2.real_rat 2
@[simp] theorem real_three : (3 : Q2).real = 3 := Q2.real_rat 3
@[simp] theorem real_seven : (7 : Q2).real = 7 := Q2.real_rat 7
@[simp] theorem real_ten : (10 : Q2).real = 10 := Q2.real_rat 10
@[simp] theorem real_eleven : (11 : Q2).real = 11 := Q2.real_rat 11
@[simp] theorem real_twelve : (12 : Q2).real = 12 := Q2.real_rat 12

theorem real_div (u v : Q2) (hv : v.a*v.a-2*v.b*v.b ≠ 0) :
    (u/v).real = u.real / v.real := by
  change (u*v⁻¹).real = _
  rw [Q2.real_mul, Q2.real_inv _ hv]
  rfl

theorem inner_reference (u v : High.V) :
    inner reference (fun j => (u j).real) (fun j => (v j).real) = (High.dot u v).real := by
  rw [High.real_dot]
  simp only [inner, gram_reference]

theorem inner_Y_reference (v : High.V) :
    inner reference Y (fun j => (v j).real) = (High.dot High.Y v).real :=
  inner_reference High.Y v

theorem offset_reference (i : Fin 8) : offset reference i = 0 := by
  fin_cases i <;> simp [offset, reference, HighVariation.xi0, Q2.real]

theorem gradient_reference_vector (i : Fin 8) :
    gradient HighParameters.reference i = fun j => (High.grad i j).real := by
  funext j
  exact gradient_reference i j

theorem H1_reference : H1 HighParameters.reference = Q2.s.real := by
  change 1 + rq = Q2.s.real
  simp [rq, High.q]

theorem H2_reference : H2 HighParameters.reference = Q2.s.real := by
  change 1 + rq = Q2.s.real
  simp [rq, High.q]

theorem plane_reference (i : Fin 8) (v : High.V) :
    plane HighParameters.reference reference i (fun j => (v j).real) = (High.dot (High.grad i) v).real := by
  simp only [plane, gradient_reference_vector, offset_reference, inner_reference, sub_zero]

theorem slope_reference (i : Fin 7) (j : Fin 4) :
    slope HighParameters.reference reference i j = (High.slope i j).real := by
  fin_cases j <;>
    simp (disch := decide +kernel) [slope, High.slope, gradient_reference_vector,
      position_reference_vector, inner_Y_reference, inner_reference, H1_reference, H2_reference,
      real_div]

theorem endpointResidual_reference (i : Fin 8) (e : Fin 2) (j : Fin 12) :
    endpointResidual HighParameters.reference reference i e j = (High.endpoint i e j).real := by
  fin_cases j <;>
    simp (disch := decide +kernel) [endpointResidual, High.endpoint, endpoint_reference_vector,
      plane_reference, inner_Y_reference, inner_reference, position_reference_vector, H1_reference,
      real_div]

theorem suffixResidual_reference (i : Fin 8) (e : Fin 2) :
    suffixResidual HighParameters.reference reference i e = (High.suffixHeight i e).real := by
  simp (disch := decide +kernel) [suffixResidual, High.suffixHeight, endpoint_reference_vector,
    plane_reference, inner_Y_reference, H2_reference, rq, real_div]

theorem strict_endpoint_reference (t : StrictEndpoint) :
    0 < endpointResidual HighParameters.reference reference t.val.1 t.val.2.1 t.val.2.2 := by
  rw [endpointResidual_reference]
  apply Q2.real_pos_of_lower_pos
  obtain ⟨⟨i,e,j⟩,h⟩ := t
  have hc : if High.structuralZero i e j then High.endpoint i e j = 0 else
      0 < (High.endpoint i e j).lower := by
    fin_cases i <;> fin_cases e
    · exact High.endpoint_0_0_classified j
    · exact High.endpoint_0_1_classified j
    · exact High.endpoint_1_0_classified j
    · exact High.endpoint_1_1_classified j
    · exact High.endpoint_2_0_classified j
    · exact High.endpoint_2_1_classified j
    · exact High.endpoint_3_0_classified j
    · exact High.endpoint_3_1_classified j
    · exact High.endpoint_4_0_classified j
    · exact High.endpoint_4_1_classified j
    · exact High.endpoint_5_0_classified j
    · exact High.endpoint_5_1_classified j
    · exact High.endpoint_6_0_classified j
    · exact High.endpoint_6_1_classified j
    · exact High.endpoint_7_0_classified j
    · exact High.endpoint_7_1_classified j
  simpa only [h, Bool.false_eq_true, ↓reduceIte] using hc

theorem strict_suffix_reference (t : StrictSuffix) :
    0 < suffixResidual HighParameters.reference reference t.val.1 t.val.2 := by
  rw [suffixResidual_reference]
  apply Q2.real_pos_of_lower_pos
  obtain ⟨⟨i,e⟩,h⟩ := t
  fin_cases i <;> fin_cases e
  · exact High.suffix_height_0_0_positive
  · exact High.suffix_height_0_1_positive
  · exact High.suffix_height_1_0_positive
  · exact High.suffix_height_1_1_positive
  · exact High.suffix_height_2_0_positive
  · exact High.suffix_height_2_1_positive
  · exact High.suffix_height_3_0_positive
  · exact High.suffix_height_3_1_positive
  · exact High.suffix_height_4_0_positive
  · exact High.suffix_height_4_1_positive
  · exact High.suffix_height_5_0_positive
  · exact High.suffix_height_5_1_positive
  · exact High.suffix_height_6_0_positive
  · exact High.suffix_height_6_1_positive
  · exact High.suffix_height_7_0_positive
  · exact False.elim (h rfl)

theorem reference_StrictGood : StrictGood HighParameters.reference reference := by
  intro i
  rcases i with ⟨i,j⟩ | t | t
  · change 0 < slope _ _ _ _
    rw [slope_reference]
    exact High.reference_slope_positive i j
  · exact strict_endpoint_reference t
  · exact strict_suffix_reference t

end
end SilverAudit.HighNeighborhood
