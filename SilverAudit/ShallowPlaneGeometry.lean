-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ExteriorOpenBand

namespace SilverAudit.Shallow
open Set
noncomputable section
set_option maxHeartbeats 2800000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def firstGradient (X Y : E) (a H : ℝ) : E := H⁻¹ • (X+a • Y)
def secondGradient (Y : E) (a u : ℝ) : E := (-a/u) • Y
def firstPoint (X Y : E) (a v : ℝ) : E := v • X-((1-v)*a) • Y

theorem first_plane_value (X Y : E) (a H C v : ℝ) (hXY : inner ℝ X Y=0) :
    inner ℝ (firstGradient X Y a H) (firstPoint X Y a v)-C=
      (v*‖X‖^2-(1-v)*a^2*‖Y‖^2)/H-C := by
  have hYX : inner ℝ Y X=0 := by rw [real_inner_comm]; exact hXY
  simp only [firstGradient,firstPoint,real_inner_smul_left,inner_sub_right,inner_add_left,
    real_inner_smul_right,hXY,hYX,zero_mul,mul_zero,add_zero,zero_sub,real_inner_self_eq_norm_sq]
  ring

theorem second_plane_value (X Y : E) (a u v : ℝ) (hXY : inner ℝ X Y=0) :
    inner ℝ (secondGradient Y a u) (firstPoint X Y a v)=((1-v)*a^2*‖Y‖^2)/u := by
  have hYX : inner ℝ Y X=0 := by rw [real_inner_comm]; exact hXY
  simp only [secondGradient,firstPoint,real_inner_smul_left,inner_sub_right,real_inner_smul_right,
    hYX,mul_zero,zero_sub,real_inner_self_eq_norm_sq]
  ring

theorem source_firstPoint (X Y : E) (a v : ℝ) (hXY : inner ℝ X Y=0) :
    inner ℝ X (firstPoint X Y a v)=v*‖X‖^2 := by
  simp only [firstPoint,inner_sub_right,real_inner_smul_right,hXY,mul_zero,sub_zero,real_inner_self_eq_norm_sq]

theorem old_plane_firstPoint (X Y g : E) (a v c : ℝ) (hX : inner ℝ g X=0) :
    inner ℝ g (firstPoint X Y a v)-c=(v-1)*a*inner ℝ g Y-c := by
  simp only [firstPoint,inner_sub_right,real_inner_smul_right,hX,mul_zero,zero_sub]
  ring

theorem old_plane_first_nonpositive (X Y g : E) (a v c : ℝ)
    (hX : inner ℝ g X=0) (hY : 0 ≤ inner ℝ g Y) (ha : 0 ≤ a) (hv : v ≤ 1) (hc : 0 ≤ c) :
    inner ℝ g (firstPoint X Y a v)-c ≤ 0 := by
  rw [old_plane_firstPoint X Y g a v c hX]
  have hm := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith : v-1 ≤ 0) ha) hY
  linarith only [hm,hc]

theorem old_plane_first_overshoot (X Y g : E) (a v c ε H L : ℝ)
    (hX : inner ℝ g X=0) (ha : 0 ≤ a) (hc : 0 ≤ c) (hH : 0<H)
    (hv : 1 ≤ v) (hvε : v ≤ 1+ε/H) (hY0 : 0 ≤ inner ℝ g Y) (hY : inner ℝ g Y ≤ L) :
    inner ℝ g (firstPoint X Y a v)-c ≤ (ε/H)*a*L := by
  rw [old_plane_firstPoint X Y g a v c hX]
  have hL : 0 ≤ L := hY0.trans hY
  have h1 := mul_le_mul_of_nonneg_left hY (mul_nonneg (by linarith : 0 ≤ v-1) ha)
  have h2 := mul_le_mul_of_nonneg_right (by linarith only [hvε] : v-1 ≤ ε/H) (mul_nonneg ha hL)
  nlinarith only [h1,h2,hc]

theorem second_negative_ray (X Y : E) (a H u C b : ℝ) (hXY : inner ℝ X Y=0)
    (ha : 0 ≤ a) (hH : 0<H) (hu : 0<u) (hC : 0 ≤ C) (hb : 0 ≤ b) :
    inner ℝ (firstGradient X Y a H) (-b • Y)-C ≤ 0 ∧
      0 ≤ inner ℝ (secondGradient Y a u) (-b • Y) := by
  simp only [firstGradient,secondGradient,real_inner_smul_left,inner_add_left,real_inner_smul_right,
    hXY,mul_zero,zero_add,real_inner_self_eq_norm_sq]
  have h1 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hH.le)
    (mul_nonpos_of_nonneg_of_nonpos ha (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (sq_nonneg ‖Y‖)))
  have h2 := mul_nonneg (div_nonneg ha hu.le) (mul_nonneg hb (sq_nonneg ‖Y‖))
  constructor
  · nlinarith only [h1,hC]
  · have heq : -b*(-a/u*‖Y‖^2)=a/u*(b*‖Y‖^2) := by ring
    rw [heq]
    exact h2

theorem two_gradient_boundary (X Y : E) (a H u ell : ℝ) (hH : H ≠ 0) (hu : u ≠ 0) (ha : a=u/ell) (hell : ell ≠ 0) :
    X-H • firstGradient X Y a H=-a • Y ∧
      X-H • firstGradient X Y a H-(u+ell) • secondGradient Y a u=Y := by
  constructor
  · simp only [firstGradient,smul_smul,mul_inv_cancel₀ hH,one_smul]
    module
  · simp only [firstGradient,secondGradient,smul_smul,mul_inv_cancel₀ hH,one_smul]
    have heq : -a-(u+ell)*(-a/u)=1 := by rw [ha]; field_simp; ring
    calc
      _ = (-a-(u+ell)*(-a/u)) • Y := by module
      _ = Y := by rw [heq,one_smul]

end
end SilverAudit.Shallow
