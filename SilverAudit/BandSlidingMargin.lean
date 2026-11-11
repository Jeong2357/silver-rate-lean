-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CounterexampleBandPower

namespace SilverAudit.Bands
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 3000000

/-- The enlarged raw band supplies the entire logarithmic sliding window,
including the fixed good-edge shadow width. The effective map expands this
margin rather than requiring a derivative approximation. -/
theorem band_sliding_margin (c1 ξ : ℝ) (hc1 : c1<1/8) (hξ : 0<ξ) :
    ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ u : ℝ,u0 ≤ u →
      Real.log (Real.exp ((1+2*ξ)*u)-Real.exp (c1*u))+
        Silver.nu⁻¹*Real.log u+Real.log Silver.rho ≤
      Real.log (Real.exp ((1+3*ξ)*u)-Real.exp (c1*u)) := by
  have hνξ : 0<Silver.nu*ξ/2 := div_pos (mul_pos Silver.nu_positive hξ) (by norm_num)
  have hlog : ∀ᶠ u : ℝ in atTop,Real.log u/u<Silver.nu*ξ/2 :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.eventually_lt_const hνξ
  obtain ⟨v,hv⟩ := eventually_atTop.mp hlog
  let u0 := max 1 (max v (2*Real.log Silver.rho/ξ))
  refine ⟨u0,le_max_left _ _,fun u hu => ?_⟩
  have huone : 1 ≤ u := (le_max_left _ _).trans hu
  have hup : 0<u := by linarith
  have huv : v ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have hur : 2*Real.log Silver.rho/ξ ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans hu)
  have hlogu := (div_le_iff₀ hup).mp (hv u huv).le
  have hlogν : Silver.nu⁻¹*Real.log u ≤ ξ*u/2 := by
    have hd : Real.log u/Silver.nu ≤ ξ*u/2 := (div_le_iff₀ Silver.nu_positive).mpr (by nlinarith)
    simpa only [div_eq_inv_mul] using hd
  have hr := (div_le_iff₀ hξ).mp hur
  have hBL : Real.exp (c1*u)<Real.exp ((1+2*ξ)*u) := Real.exp_lt_exp.mpr (by nlinarith)
  have hexpand := effective_interval_expansion (Real.exp (c1*u)) ((1+2*ξ)*u) ((1+3*ξ)*u)
    (Real.exp_nonneg _) (by nlinarith) hBL
  nlinarith only [hexpand,hlogν,hr]

end
end SilverAudit.Bands
