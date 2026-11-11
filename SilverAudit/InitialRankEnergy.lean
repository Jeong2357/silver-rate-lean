-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RankPaddedFloor

namespace SilverAudit.Bands
open Silver
noncomputable section
set_option maxHeartbeats 1800000

/-- The globally proved scalar minimum scales to any positive pivot. -/
theorem scaled_scalar_minimum (x t : ℝ) (hx : 0 < x) (ht : 0 < t) :
    minimum*t^nu ≤ x^nu-coefficient*t^nu*(Real.log x-Real.log t) := by
  have hh := scalarPotential_lower (x/t) (div_pos hx ht)
  unfold scalarPotential at hh
  rw [Real.div_rpow hx.le ht.le,Real.log_div hx.ne' ht.ne'] at hh
  have hp := Real.rpow_pos_of_pos ht nu
  have hm := mul_le_mul_of_nonneg_right hh hp.le
  have hid : (x^nu/t^nu-coefficient*(Real.log x-Real.log t))*t^nu=
      x^nu-coefficient*t^nu*(Real.log x-Real.log t) := by field_simp <;> ring
  rw [hid] at hm
  exact hm

/-- Summing the scalar minimum over the actual gaps gives the initial energy
lower bound directly, without a new optimization assumption. -/
theorem mass_log_energy_lower (masses : List ℝ) (t : ℝ) (ht : 0 < t)
    (hm : ∀ x ∈ masses, 0 < x) :
    (masses.length : ℝ)*minimum*t^nu ≤
      massPotential masses-coefficient*t^nu*(Real.log masses.prod-(masses.length : ℝ)*Real.log t) := by
  induction masses with
  | nil => simp [massPotential]
  | cons x xs ih =>
    have hx := hm x (by simp)
    have hxs : ∀ y ∈ xs, 0 < y := fun y hy => hm y (by simp [hy])
    have hxprod := list_product_positive xs hxs
    have h1 := scaled_scalar_minimum x t hx ht
    have h2 := ih hxs
    unfold massPotential at h2
    simp only [massPotential,List.map_cons,List.sum_cons,List.prod_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [Real.log_mul hx.ne' hxprod.ne']
    nlinarith

/-- A generic initial rank budget for literal positive mass and pivot lists. -/
theorem initial_energy_lower (masses pivots : List ℝ) (K : ℕ) (t Λ ε : ℝ)
    (ht : 0 < t) (hΛ : 0 < Λ) (hm : ∀ x ∈ masses, 0 < x)
    (hcount : masses.length=K+1) (hp : 0 < pivots.prod) (hprod : t^K ≤ pivots.prod)
    (hlog : Real.log t-Real.log Λ ≤ ε*((K : ℝ)+1)) :
    ((K : ℝ)+1)*(minimum-coefficient*ε)*t^nu ≤
      massPotential masses-coefficient*t^nu*(logCost masses pivots-Real.log Λ) := by
  have henergy := mass_log_energy_lower masses t ht hm
  rw [hcount] at henergy
  push_cast at henergy
  have hprodlog := Real.log_le_log (pow_pos ht K) hprod
  rw [Real.log_pow] at hprodlog
  have htν := Real.rpow_pos_of_pos ht nu
  have hcoef : 0 ≤ coefficient*t^nu := mul_nonneg coefficient_positive.le htν.le
  have hlogmul := mul_le_mul_of_nonneg_left hlog hcoef
  have hprodmul := mul_le_mul_of_nonneg_left hprodlog hcoef
  unfold logCost
  rw [Real.log_div (list_product_positive masses hm).ne' hp.ne']
  nlinarith

end
end SilverAudit.Bands
