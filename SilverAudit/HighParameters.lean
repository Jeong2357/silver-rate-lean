-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighParameterData
import SilverAudit.HighDerivative
import SilverAudit.AnalyticMatrix

namespace SilverAudit.HighParameters
open SilverAudit.HighAffine
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0

/-- Coordinate order: a₁,t₁,u₁,k₁,t₂,u₂,k₂,P₀,J₀,P₁,J₁,P₂,J₂,P₃,J₃,μ. -/
abbrev Param := Fin 16 → ℝ
abbrev Vector := Fin 8 → ℝ
def rq : ℝ := High.q.real
def reference : Param :=
  ![1,1,1,rq,1,1,rq,rq,rq*rq,rq,rq*rq,rq,rq*rq,rq,rq*rq,0]
def gap (θ : Param) : Fin 8 → ℝ :=
  ![θ 7, θ 1-θ 7-θ 8, θ 9, θ 2-θ 9-θ 10,
    θ 11, θ 4-θ 11-θ 12, θ 13, θ 5-θ 13-θ 14]
def pivot (θ : Param) : Fin 7 → ℝ := ![θ 8,θ 3,θ 10,θ 2/θ 0,θ 12,θ 6,θ 14]
def phase (θ : Param) (i : Fin 7) : ℝ := gap θ i.castSucc + pivot θ i
def gradient (θ : Param) (i : Fin 8) : Vector := fun j =>
  if i = 7 then -(rq / θ 5) * (High.Y j).real else (High.grad i j).real
def position (θ : Param) (i : Fin 8) : Vector := fun j =>
  gap θ 7 * gradient θ 7 j + ∑ k : Fin 7,
    if i.val ≤ k.val then phase θ k * gradient θ k.castSucc j else 0
def endpoint (θ : Param) (i : Fin 8) (e : Fin 2) : Vector := fun j =>
  position θ i j - (if e = 0 then θ 15 else gap θ i) * gradient θ i j

def bilinearCoeff (u v : Vector) (k : Fin 36) : ℝ :=
  let ij := upper k
  if ij.1 = ij.2 then u ij.1 * v ij.2 else u ij.1 * v ij.2 + u ij.2 * v ij.1
def activeCoeff (θ : Param) (r : Fin 16) (k : Fin 43) : ℝ :=
  let ij := pair r
  if h : k.val < 36 then
    bilinearCoeff (fun j => gradient θ ij.1 j - gradient θ ij.2 j)
      (endpoint θ ij.1 1) ⟨k.val,h⟩
  else (if k.val = 36 + ij.2.val then 1 else 0) - (if k.val = 36 + ij.1.val then 1 else 0)
def coefficients (θ : Param) : Matrix (Fin 25) (Fin 43) ℝ := fun r k =>
  if h : r.val < 7 then (if k.val = 36+r.val then 1 else 0)
  else if h' : r.val < 23 then activeCoeff θ ⟨r.val-7,by omega⟩ k
  else if hk : k.val < 36 then
    if r.val = 23 then bilinearCoeff (fun j => (High.Y j).real) (fun j => (High.Y j).real) ⟨k.val,hk⟩
    else bilinearCoeff (position θ 0) (fun j => (High.Y j).real) ⟨k.val,hk⟩
  else 0
def minor (θ : Param) : Matrix (Fin 25) (Fin 25) ℝ := (coefficients θ).submatrix id columns
def rhs : Fin 25 → ℝ := fun i => if i = 23 then 1 else 0

theorem rq_equation : rq * rq + 2 * rq = 1 := by
  simpa only [pow_two, ← HighVariation.real_q, rq] using ClockSplit.q_equation

theorem gap_reference (i : Fin 8) : gap reference i = rq := by
  have h := rq_equation
  fin_cases i <;> simp [gap, reference] <;> nlinarith

theorem phase_reference (i : Fin 7) : phase reference i = (High.tau i).real := by
  simp only [phase, gap_reference]
  rw [High.tau_formula]
  have ht : (2 : Q2).real = 2 := by
    change (Q2.rat 2).real = 2
    norm_num
  fin_cases i <;> simp [pivot, reference, rq, ht] <;> ring

theorem gradient_reference (i j : Fin 8) : gradient reference i j = (High.grad i j).real := by
  by_cases hi : i = 7
  · subst i
    rw [High.grad_formula.2]
    simp [gradient, reference, High.vscale, rq]
  · simp [gradient, hi]

theorem position_reference (i j : Fin 8) : position reference i j = (High.x i j).real := by
  rw [High.x_closed_form]
  simp only [position, gap_reference, gradient_reference, phase_reference,
    Q2.real_add, Q2.real_mul, Q2.real_sum, apply_ite Q2.real, Q2.real_zero, rq]

theorem endpoint_reference (i : Fin 8) (e : Fin 2) (j : Fin 8) :
    endpoint reference i e j = (High.z i e j).real := by
  simp only [endpoint, position_reference, gradient_reference, gap_reference,
    High.z, Q2.real_sub, Q2.real_mul, apply_ite Q2.real, Q2.real_zero]
  simp [reference, rq]

theorem position_reference_vector (i : Fin 8) :
    position reference i = fun j => (High.x i j).real := by
  funext j
  exact position_reference i j

theorem endpoint_reference_vector (i : Fin 8) (e : Fin 2) :
    endpoint reference i e = fun j => (High.z i e j).real := by
  funext j
  exact endpoint_reference i e j

theorem bilinearCoeff_real (u v : High.V) (k : Fin 36) :
    bilinearCoeff (fun j => (u j).real) (fun j => (v j).real) k =
      (HighAffine.bilinearCoeff u v k).real := by
  simp only [bilinearCoeff, HighAffine.bilinearCoeff, apply_ite Q2.real,
    Q2.real_add, Q2.real_mul]

theorem activeCoeff_reference (r : Fin 16) (k : Fin 43) :
    activeCoeff reference r k = (HighAffine.activeCoeff r k).real := by
  simp only [activeCoeff, HighAffine.activeCoeff, apply_dite Q2.real,
    gradient_reference, endpoint_reference_vector]
  by_cases hk : k.val < 36
  · simp only [dif_pos hk]
    simpa only [Q2.real_sub] using bilinearCoeff_real
      (fun j => High.grad (pair r).1 j - High.grad (pair r).2 j) (High.z (pair r).1 1) _
  · simp only [dif_neg hk, Q2.real_sub, apply_ite Q2.real, Q2.real_zero, Q2.real_one]

theorem coefficients_reference : coefficients reference = realA := by
  ext r k
  change _ = (HighAffine.A r k).real
  rw [coefficients_match]
  simp only [coefficients, HighAffine.coefficient, apply_dite Q2.real,
    apply_ite Q2.real, Q2.real_zero, Q2.real_one, activeCoeff_reference,
    position_reference_vector, bilinearCoeff_real]

theorem minor_reference : minor reference = realMinor := by
  simp only [minor, coefficients_reference, realMinor]

theorem minor_reference_det : (minor reference).det ≠ 0 := by
  rw [minor_reference]
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp minor_isUnit)

@[fun_prop] theorem analytic_coordinate (θ : Param) (i : Fin 16) :
    AnalyticAt ℝ (fun t : Param => t i) θ :=
  (ContinuousLinearMap.proj (R := ℝ) i).analyticAt θ

@[fun_prop] theorem analytic_gap (θ : Param) (i : Fin 8) :
    AnalyticAt ℝ (fun t => gap t i) θ := by
  fin_cases i <;> dsimp [gap] <;> fun_prop

@[fun_prop] theorem analytic_pivot (θ : Param) (h0 : θ 0 ≠ 0) (i : Fin 7) :
    AnalyticAt ℝ (fun t => pivot t i) θ := by
  fin_cases i <;> dsimp [pivot] <;> fun_prop (disch := assumption)

@[fun_prop] theorem analytic_phase (θ : Param) (h0 : θ 0 ≠ 0) (i : Fin 7) :
    AnalyticAt ℝ (fun t => phase t i) θ := by
  exact (analytic_gap θ _).add (analytic_pivot θ h0 i)

@[fun_prop] theorem analytic_gradient (θ : Param) (h5 : θ 5 ≠ 0) (i j : Fin 8) :
    AnalyticAt ℝ (fun t => gradient t i j) θ := by
  unfold gradient
  split_ifs <;> fun_prop (disch := assumption)

@[fun_prop] theorem analytic_position (θ : Param) (h0 : θ 0 ≠ 0) (h5 : θ 5 ≠ 0)
    (i j : Fin 8) : AnalyticAt ℝ (fun t => position t i j) θ := by
  unfold position
  apply ((analytic_gap θ 7).mul (analytic_gradient θ h5 7 j)).add
  apply Finset.analyticAt_fun_sum
  intro k _
  split_ifs <;> fun_prop (disch := assumption)

@[fun_prop] theorem analytic_endpoint (θ : Param) (h0 : θ 0 ≠ 0) (h5 : θ 5 ≠ 0)
    (i : Fin 8) (e : Fin 2) (j : Fin 8) : AnalyticAt ℝ (fun t => endpoint t i e j) θ := by
  unfold endpoint
  split_ifs <;> fun_prop (disch := assumption)

theorem analytic_bilinearCoeff {u v : Param → Vector} {θ : Param}
    (hu : ∀ j, AnalyticAt ℝ (fun t => u t j) θ)
    (hv : ∀ j, AnalyticAt ℝ (fun t => v t j) θ) (k : Fin 36) :
    AnalyticAt ℝ (fun t => bilinearCoeff (u t) (v t) k) θ := by
  dsimp only [bilinearCoeff]
  split_ifs <;> fun_prop

theorem analytic_activeCoeff (θ : Param) (h0 : θ 0 ≠ 0) (h5 : θ 5 ≠ 0)
    (r : Fin 16) (k : Fin 43) : AnalyticAt ℝ (fun t => activeCoeff t r k) θ := by
  unfold activeCoeff
  split_ifs
  · apply analytic_bilinearCoeff
    · intro j; fun_prop (disch := assumption)
    · intro j; exact analytic_endpoint θ h0 h5 _ _ _
  · exact analyticAt_const

theorem analytic_coefficients (θ : Param) (h0 : θ 0 ≠ 0) (h5 : θ 5 ≠ 0)
    (r : Fin 25) (k : Fin 43) : AnalyticAt ℝ (fun t => coefficients t r k) θ := by
  unfold coefficients
  split_ifs
  all_goals first
    | exact analyticAt_const
    | exact analytic_activeCoeff θ h0 h5 _ _
    | apply analytic_bilinearCoeff
      · intro j; exact analytic_position θ h0 h5 _ _
      · intro j; exact analyticAt_const

theorem analytic_minor (θ : Param) (h0 : θ 0 ≠ 0) (h5 : θ 5 ≠ 0) (i j : Fin 25) :
    AnalyticAt ℝ (fun t => minor t i j) θ := analytic_coefficients θ h0 h5 i (columns j)

theorem eventually_minor_invertible : ∀ᶠ θ in nhds reference, (minor θ).det ≠ 0 :=
  AnalyticMatrix.eventually_det_ne_zero
    (analytic_minor reference (by change (1 : ℝ) ≠ 0; norm_num)
      (by change (1 : ℝ) ≠ 0; norm_num)) minor_reference_det

end
end SilverAudit.HighParameters
