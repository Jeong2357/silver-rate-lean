-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ShallowCostAlgebra

namespace SilverAudit.Shallow
open Silver
noncomputable section
set_option maxHeartbeats 4200000

/-- The complete scalar fallback-cost inequality, after the actual two
arcs and the source norm have been selected. The constants are explicit:
three times the denominator error and twice the absolute gain sum. -/
theorem shallow_fallback_cost (t u k ell kR ML MR M A B h N X F O P R e : ℝ)
    (ht : 0<t) (hu : 0<u) (hk : 0<k) (hell : 0<ell) (hkR : 0<kR)
    (hML : 0<ML) (hMR : 0<MR) (hM : 0<M) (hA : 0<A) (hB : 0<B)
    (hh : 2<h) (hN : 0<N) (hX : 0<X) (hF : 0<F) (hO : 0<O)
    (hP : M ≤ P) (hR : kR ≤ R) (he : 0 ≤ e)
    (hnorm : (X/(((u/ell)^2*(t*ML/(k*u)))*N))*(F/A)^2 ≤ 1+e)
    (hord : O ≤ (1+e)*B) :
    ((h-2)/P)^2*Real.exp (-3*e-2*(|gain ML MR ell M|+|gain t u k ML|+|gain A B kR MR|)) ≤
      (N/X)*(R/F)^2*((h-1)/O)^2 := by
  let G := gain ML MR ell M
  let L := gain t u k ML
  let Rg := gain A B kR MR
  have hD : 0<(u/ell)^2*(t*ML/(k*u)) :=
    mul_pos (sq_pos_of_pos (div_pos hu hell)) (div_pos (mul_pos ht hML) (mul_pos hk hu))
  have hcontrol := shallow_denominator_control N X ((u/ell)^2*(t*ML/(k*u))) F A O B R kR h e
    hN hX hD hF hA hO hB hkR hR he hnorm hord
  have hprod := shallow_gain_product t u k ell kR ML MR M A B h ht hu hk hell hkR hML hMR hM hA hB
  rw [hprod] at hcontrol
  change (((h-1)/M)^2*Real.exp (L+2*G+2*Rg))*Real.exp (-3*e) ≤ _ at hcontrol
  have hrewrite : (((h-1)/M)^2*Real.exp (L+2*G+2*Rg))*Real.exp (-3*e)=
      ((h-1)/M)^2*Real.exp (L+2*G+2*Rg-3*e) := by
    rw [mul_assoc,← Real.exp_add]
    congr 2
    ring
  rw [hrewrite] at hcontrol
  have hP0 : 0<P := hM.trans_le hP
  have hnum : 0 ≤ h-2 := by linarith
  have hratio : (h-2)/P ≤ (h-1)/M := by
    exact (div_le_div_of_nonneg_left hnum hM hP).trans
      (div_le_div_of_nonneg_right (by linarith : h-2 ≤ h-1) hM.le)
  have hlo : 0 ≤ (h-2)/P := div_nonneg hnum hP0.le
  have hhi : 0 ≤ (h-1)/M := div_nonneg (by linarith) hM.le
  have hsq : ((h-2)/P)^2 ≤ ((h-1)/M)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hratio) (add_nonneg hlo hhi)]
  have hscore := gain_score_lower G L Rg
  have hexp : Real.exp (-3*e-2*(|G|+|L|+|Rg|)) ≤ Real.exp (L+2*G+2*Rg-3*e) :=
    Real.exp_le_exp.mpr (by linarith only [hscore])
  have hbound := mul_le_mul hsq hexp (Real.exp_nonneg _) (sq_nonneg ((h-1)/M))
  exact hbound.trans hcontrol

end
end SilverAudit.Shallow
