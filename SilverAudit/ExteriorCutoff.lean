-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ExteriorLongPaths

namespace SilverAudit.Bands
open Silver
noncomputable section
set_option maxHeartbeats 2600000

/-- Fixed geometric edge estimates give a logarithmic cutoff, a strictly
sublinear exceptional weight, and a sufficiently small height exponent. -/
theorem exterior_cutoff_parameters (a : ℝ) (ha : 0<a) (ha2 : 2*a<1) :
    ∃ γ β c : ℝ,0<γ ∧ γ<a/4 ∧ β<1 ∧ 0<c ∧ 2*a ≤ β ∧
      ∀ u : ℝ,1 ≤ u →
        (3/4:ℝ)^(Nat.ceil (c*Real.log u))*u ≤ u^β ∧
        (4*rho)^(Nat.ceil (c*Real.log u)) ≤ (4*rho)*u^γ := by
  let Q := 4*rho
  let γ := a/8
  let c := γ/(2*Real.log Q)
  let β := max (2*a) (1+c*Real.log (3/4))
  have hQ1 : 1<Q := by dsimp [Q]; nlinarith [rho_bounds.1]
  have hQ : 0<Q := by linarith
  have hlogQ : 0<Real.log Q := Real.log_pos hQ1
  have hlogq : Real.log (3/4:ℝ)<0 := Real.log_neg (by norm_num) (by norm_num)
  have hγ : 0<γ := by dsimp [γ]; positivity
  have hc : 0<c := div_pos hγ (by positivity)
  have hcQ : c*Real.log Q=γ/2 := by
    dsimp only [c]
    field_simp
    <;> ring
  refine ⟨γ,β,c,hγ,by dsimp [γ]; linarith,?_,hc,le_max_left _ _,?_⟩
  · exact max_lt ha2 (by nlinarith only [mul_neg_of_pos_of_neg hc hlogq])
  · intro u hu
    have hu0 : 0<u := by linarith
    have hlogu : 0 ≤ Real.log u := Real.log_nonneg hu
    let k := Nat.ceil (c*Real.log u)
    have hklo : c*Real.log u ≤ (k:ℝ) := Nat.le_ceil _
    have hkhi : (k:ℝ) ≤ c*Real.log u+1 := (Nat.ceil_lt_add_one (mul_nonneg hc.le hlogu)).le
    have hexpq : (3/4:ℝ)^k*u=Real.exp ((k:ℝ)*Real.log (3/4)+Real.log u) := by
      rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<3/4),Real.exp_log hu0]
    have hexpQ : Q^k=Real.exp ((k:ℝ)*Real.log Q) := by
      rw [Real.exp_nat_mul,Real.exp_log hQ]
    constructor
    · change (3/4:ℝ)^k*u ≤ u^β
      rw [hexpq,Real.rpow_def_of_pos hu0]
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ (c*Real.log u)*Real.log (3/4)+Real.log u :=
          add_le_add (mul_le_mul_of_nonpos_right hklo hlogq.le) le_rfl
        _ = (1+c*Real.log (3/4))*Real.log u := by ring
        _ ≤ β*Real.log u := mul_le_mul_of_nonneg_right (le_max_right _ _) hlogu
        _ = Real.log u*β := mul_comm _ _
    · change Q^k ≤ Q*u^γ
      rw [hexpQ,Real.rpow_def_of_pos hu0]
      have hrewrite : Q*Real.exp (Real.log u*γ)=Real.exp (Real.log Q+Real.log u*γ) := by
        rw [Real.exp_add,Real.exp_log hQ]
      rw [hrewrite]
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ (c*Real.log u+1)*Real.log Q := mul_le_mul_of_nonneg_right hkhi hlogQ.le
        _ = Real.log Q+(γ/2)*Real.log u := by
          calc
            _ = Real.log Q+(c*Real.log Q)*Real.log u := by ring
            _ = _ := by rw [hcQ]
        _ ≤ Real.log Q+Real.log u*γ := by nlinarith only [mul_nonneg hγ.le hlogu]

end
end SilverAudit.Bands
