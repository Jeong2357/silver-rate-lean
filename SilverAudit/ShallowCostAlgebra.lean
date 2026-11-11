-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GoodShallowNeighborhood

namespace SilverAudit.Shallow
open Silver
noncomputable section
set_option maxHeartbeats 4200000

theorem exponential_gain (a b t z : ℝ) (ha : 0<a) (hb : 0<b) (ht : 0<t) (hz : 0<z) :
    Real.exp (gain a b t z)=t*z/(a*b) := Real.exp_log (div_pos (mul_pos ht hz) (mul_pos ha hb))

/-- Exact cancellation of the three local gains in the shallow cost.
All masses are the original pad-one masses; no error estimate is used. -/
theorem shallow_gain_product (t u k ell kR ML MR M A B h : ℝ)
    (ht : 0<t) (hu : 0<u) (hk : 0<k) (hell : 0<ell) (hkR : 0<kR)
    (hML : 0<ML) (hMR : 0<MR) (hM : 0<M) (hA : 0<A) (hB : 0<B) :
    (1/((u/ell)^2*(t*ML/(k*u))))*(kR/A)^2*((h-1)/B)^2=
      ((h-1)/M)^2*Real.exp (gain t u k ML+2*gain ML MR ell M+2*gain A B kR MR) := by
  have htwice (x : ℝ) : Real.exp (2*x)=(Real.exp x)^2 := by
    simpa only [Nat.cast_ofNat] using Real.exp_nat_mul x 2
  rw [Real.exp_add,Real.exp_add,htwice,htwice,exponential_gain t u k ML ht hu hk hML,
    exponential_gain ML MR ell M hML hMR hell hM,exponential_gain A B kR MR hA hB hkR hMR]
  field_simp
  <;> ring

theorem reciprocal_cube_error (e : ℝ) (he : 0 ≤ e) : Real.exp (-3*e) ≤ 1/(1+e)^3 := by
  have hepos : 0<1+e := by linarith
  have hlog : Real.log (1+e) ≤ e := by linarith only [Real.log_le_sub_one_of_pos hepos]
  have hh := Real.exp_le_exp.mpr (show -3*e ≤ -(3*Real.log (1+e)) by linarith only [hlog])
  have hid : Real.exp (-(3*Real.log (1+e)))=1/(1+e)^3 := by
    rw [Real.exp_neg]
    have heq : Real.exp (3*Real.log (1+e))=(1+e)^3 := by
      simpa only [Nat.cast_ofNat,Real.exp_log hepos] using Real.exp_nat_mul (Real.log (1+e)) 3
    rw [heq]
    ring
  rwa [hid] at hh

/-- Combine a chosen source norm and both actual arc denominators.
The three reciprocal error factors cost at most exp(-3e). -/
theorem shallow_denominator_control (N X D F A O B R k h e : ℝ)
    (hN : 0<N) (hX : 0<X) (hD : 0<D) (hF : 0<F) (hA : 0<A) (hO : 0<O) (hB : 0<B)
    (hk : 0<k) (hR : k ≤ R) (he : 0 ≤ e)
    (hnorm : (X/(D*N))*(F/A)^2 ≤ 1+e) (hord : O ≤ (1+e)*B) :
    (1/D)*(k/A)^2*((h-1)/B)^2*Real.exp (-3*e) ≤
      (N/X)*(R/F)^2*((h-1)/O)^2 := by
  have hepos : 0<1+e := by linarith
  have hscale : 0<X/(D*N)*(F/A)^2 := mul_pos (div_pos hX (mul_pos hD hN)) (sq_pos_of_pos (div_pos hF hA))
  have hOB : O/B ≤ 1+e := (div_le_iff₀ hB).mpr hord
  have hOB0 : 0 ≤ O/B := (div_pos hO hB).le
  have hOsq : (O/B)^2 ≤ (1+e)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hOB) (add_nonneg hepos.le hOB0)]
  let Q := (X/(D*N))*(F/A)^2*(O/B)^2
  have hQ : 0<Q := mul_pos hscale (sq_pos_of_pos (div_pos hO hB))
  have hQup : Q ≤ (1+e)^3 := by
    have hh := mul_le_mul hnorm hOsq (sq_nonneg (O/B)) hepos.le
    dsimp only [Q]
    nlinarith only [hh]
  have hrecip : 1/(1+e)^3 ≤ 1/Q := one_div_le_one_div_of_le hQ hQup
  have hexp : Real.exp (-3*e) ≤ 1/Q := (reciprocal_cube_error e he).trans hrecip
  have hRpos : 0<R := hk.trans_le hR
  have hRsq : (k/A)^2 ≤ (R/A)^2 := by
    have hratio := div_le_div_of_nonneg_right hR hA.le
    have hlo : 0 ≤ k/A := (div_pos hk hA).le
    have hhi : 0 ≤ R/A := (div_pos hRpos hA).le
    nlinarith only [mul_nonneg (sub_nonneg.mpr hratio) (add_nonneg hlo hhi)]
  have h1 := mul_le_mul_of_nonneg_left hRsq (div_nonneg (by norm_num : (0:ℝ) ≤ 1) hD.le)
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ((h-1)/B))
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg (-3*e))
  have h4 := mul_le_mul_of_nonneg_left hexp
    (mul_nonneg (mul_nonneg (div_nonneg (by norm_num : (0:ℝ) ≤ 1) hD.le) (sq_nonneg (R/A))) (sq_nonneg ((h-1)/B)))
  have hid : ((1/D)*(R/A)^2*((h-1)/B)^2)*(1/Q)=(N/X)*(R/F)^2*((h-1)/O)^2 := by
    dsimp only [Q]
    field_simp
    <;> ring
  rw [hid] at h4
  exact h3.trans h4

theorem gain_score_lower (G L R : ℝ) : -2*(|G|+|L|+|R|) ≤ L+2*G+2*R := by
  linarith only [(neg_abs_le G),(neg_abs_le L),(neg_abs_le R),abs_nonneg L]

end
end SilverAudit.Shallow
