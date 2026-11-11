-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TransportBandSelection

namespace SilverAudit.Transport
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 7500000

/-- Fixed collar radii leave a positive power gap below the ambient u scale. -/
theorem collar_parameters (β C0 : ℝ) (hβ : β<1) (hC0 : 0<C0) :
    ∃ κ0 κ1 c0 : ℝ,0<κ0 ∧ κ0<κ1 ∧ 0<c0 ∧ c0 ≤ 1 ∧ β+C0*κ1 ≤ 1-c0 := by
  let κ1 := (1-β)/(2*C0)
  let κ0 := κ1/2
  let c0 := min 1 ((1-β)/4)
  have hκ1 : 0<κ1 := div_pos (by linarith) (by positivity)
  have hκ0 : 0<κ0 := div_pos hκ1 (by norm_num)
  have hc0 : 0<c0 := lt_min zero_lt_one (by linarith)
  have heq : C0*κ1=(1-β)/2 := by dsimp only [κ1]; field_simp <;> ring
  refine ⟨κ0,κ1,c0,hκ0,by dsimp only [κ0]; linarith,hc0,min_le_left _ _,?_⟩
  have hh := min_le_right (1:ℝ) ((1-β)/4)
  change c0 ≤ (1-β)/4 at hh
  linarith only [hh,heq,hβ]

theorem collar_radius_data (κ0 κ1 ell L : ℝ) (hκ0 : 0<κ0) (hκ01 : κ0<κ1) (hell : 0<ell) :
    ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ u : ℝ,u0 ≤ u →
      let J := ⌊((κ1-κ0)*Real.log u)/ell⌋₊
      L ≤ κ0*Real.log u ∧
      ∀ j : ℕ,j ≤ J → 0 ≤ κ0*Real.log u+j*ell ∧ κ0*Real.log u+j*ell ≤ κ1*Real.log u := by
  let u0 := max 1 (Real.exp (L/κ0))
  refine ⟨u0,le_max_left _ _,?_⟩
  intro u hu
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have hu0 : 0<u := by linarith
  have hlog : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hlogL : L/κ0 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).mpr ((le_max_right _ _).trans hu)
  have hL : L ≤ κ0*Real.log u := by
    have hh := (div_le_iff₀ hκ0).mp hlogL
    nlinarith only [hh]
  refine ⟨hL,?_⟩
  intro j hj
  have hf := Nat.floor_le (show 0 ≤ (κ1-κ0)*Real.log u/ell by positivity)
  have hj' : (j : ℝ) ≤ ⌊((κ1-κ0)*Real.log u)/ell⌋₊ := by exact_mod_cast hj
  have hh := (le_div_iff₀ hell).mp (hj'.trans hf)
  exact ⟨by positivity,by nlinarith only [hh]⟩

theorem collar_error_bound (u W β C0 κ1 c0 Ct Cr eta τ volume : ℝ)
    (hu : 1 ≤ u) (hW : 0 ≤ W) (hC0 : 0 ≤ C0) (hCt : 0 ≤ Ct) (hCr : 0 ≤ Cr) (heta : 0 ≤ eta)
    (hc0 : c0 ≤ 1) (hgap : β+C0*κ1 ≤ 1-c0) (hτ : τ ≤ κ1*Real.log u)
    (hvolume : volume ≤ 16*Real.exp (C0*τ)*(Ct*W*u^β)) :
    Cr*W/u+(eta/u)*volume ≤ (Cr+16*Ct*eta)*W*u^(-c0) := by
  have hu0 : 0<u := by linarith
  have hexp : Real.exp (C0*τ) ≤ u^(C0*κ1) := by
    rw [Real.rpow_def_of_pos hu0]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hτ hC0]
  have hp : u^(β+C0*κ1-1) ≤ u^(-c0) :=
    Real.rpow_le_rpow_of_exponent_le hu (by linarith only [hgap])
  have hi : 1/u ≤ u^(-c0) := by
    rw [one_div,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hu (by linarith only [hc0])
  have hroot := mul_le_mul_of_nonneg_left hi (mul_nonneg hCr hW)
  rw [show Cr*W*(1/u)=Cr*W/u by ring] at hroot
  have hvol := mul_le_mul_of_nonneg_left hvolume (div_nonneg heta hu0.le)
  have hscale := mul_le_mul_of_nonneg_right hexp (mul_nonneg
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) (div_nonneg heta hu0.le))
    (mul_nonneg (mul_nonneg hCt hW) (Real.rpow_nonneg hu0.le β)))
  have heq : (16*(eta/u))*(u^(C0*κ1)*(Ct*W*u^β))=16*Ct*eta*W*u^(β+C0*κ1-1) := by
    rw [Real.rpow_sub hu0,Real.rpow_add hu0,Real.rpow_one]
    ring
  have hsmall := mul_le_mul_of_nonneg_left hp
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) hCt) heta) hW)
  rw [show (eta/u)*(16*Real.exp (C0*τ)*(Ct*W*u^β))=
    (16*(eta/u))*(Real.exp (C0*τ)*(Ct*W*u^β)) by ring] at hvol
  have heq' : (16*(eta/u))*(Real.exp (C0*τ)*(Ct*W*u^β)) ≤ 16*Ct*eta*W*u^(β+C0*κ1-1) := by
    rw [← heq]
    nlinarith only [hscale]
  nlinarith only [hroot,hvol,heq',hsmall]

end
end SilverAudit.Transport
