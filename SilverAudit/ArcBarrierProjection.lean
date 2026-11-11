-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ArcBarrierDomain

namespace SilverAudit.Arc
open Set
noncomputable section
set_option maxHeartbeats 800000

def arcProject (ε : ℝ) (hε : 0 < ε) (P : Profile (terminalAngle ε)) (R : Plane) : Plane :=
  ConvexProjection.project P.hull ⟨0,P.zero_mem_hull⟩ (hull_closed ε hε P) (convex_convexHull ℝ _) R

theorem arcProject_of_mem (ε : ℝ) (hε : 0 < ε) (P : Profile (terminalAngle ε))
    (R : Plane) (hR : R ∈ P.hull) : arcProject ε hε P R=R := by
  apply (ConvexProjection.project_iff _ _ _ _ R R).mpr
  exact ⟨hR,by intro w hw; simp⟩

theorem normal_point_value {Θ : ℝ} (P : Profile Θ) (t : ℝ) :
    inner ℝ (P.normal t) (P.point t)=P.r t := by
  rw [Profile.point,real_inner_smul_right]
  change P.r t*inner ℝ (Arc.normal (P.k t) t) (radial t)=P.r t
  rw [normal_self_radial,mul_one]

theorem arcProject_normal_ray (ε : ℝ) (hε : 0 < ε) (P : Profile (terminalAngle ε))
    (t ell : ℝ) (ht : t ∈ Icc 0 (terminalAngle ε)) (hell : 0 ≤ ell) :
    arcProject ε hε P (P.point t+ell • P.normal t)=P.point t := by
  apply (ConvexProjection.project_iff _ _ _ _ _ _).mpr
  refine ⟨P.point_mem_hull t ht,fun w hw => ?_⟩
  rw [add_sub_cancel_left,real_inner_smul_left]
  apply mul_nonpos_of_nonneg_of_nonpos hell
  rw [inner_sub_right,normal_point_value]
  exact sub_nonpos.mpr (P.hull_support t ht w hw)

theorem polar_decomposition (t : ℝ) (R : Plane) :
    R=inner ℝ (radial t) R • radial t+inner ℝ (perpendicular t) R • perpendicular t := by
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases i
  · change R 0=inner ℝ (radial t) R*Real.cos t+inner ℝ (perpendicular t) R*(-Real.sin t)
    rw [radial,perpendicular,inner_vec_left,inner_vec_left]
    linear_combination -R 0*Real.sin_sq_add_cos_sq t
  · change R 1=inner ℝ (radial t) R*Real.sin t+inner ℝ (perpendicular t) R*Real.cos t
    rw [radial,perpendicular,inner_vec_left,inner_vec_left]
    linear_combination -R 1*Real.sin_sq_add_cos_sq t

theorem normal_decomposition (k t : ℝ) : Arc.normal k t=radial t+k • perpendicular t := by
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases i <;> dsimp [Arc.normal,radial,perpendicular,vec] <;> ring

theorem active_barrier_slope {Θ : ℝ} (P : Profile Θ)
    (hk : Continuous P.k) (hr : Continuous P.r) (hkp : ∀ t, 0 < P.k t)
    (R : Plane) (hR : R ∈ P.domain) (t : ℝ) (ht : t ∈ Icc 0 Θ)
    (hactive : inner ℝ (perpendicular t) R=P.barrier t) :
    ∀ s ∈ Icc 0 Θ,
      (P.r t+P.barrier t/P.k t-inner ℝ (radial t) R)*(s-t) ≤ 0 := by
  let F := fun s => inner ℝ (perpendicular s) R-P.barrier s
  have hd : HasDerivAt F (P.r t+P.barrier t/P.k t-inner ℝ (radial t) R) t := by
    have h := (perpendicular_inner_derivative R t).sub (domainIntegral_derivative P.k P.r hk hr hkp Θ t)
    convert! h using 1
    dsimp [Profile.barrier]
    ring
  have hm : IsMaxOn F (Icc 0 Θ) t := by
    intro s hs
    change inner ℝ (perpendicular s) R-P.barrier s ≤ inner ℝ (perpendicular t) R-P.barrier t
    rw [hactive,sub_self]
    exact sub_nonpos.mpr (hR.2.2 s hs)
  intro s hs
  have h := hm.localize.hasFDerivWithinAt_nonpos hd.hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc (0 : ℝ) Θ).segment_subset ht hs))
  change (s-t)*(P.r t+P.barrier t/P.k t-inner ℝ (radial t) R) ≤ 0 at h
  simpa only [mul_comm] using h

theorem active_barrier_interior {Θ : ℝ} (P : Profile Θ)
    (hk : Continuous P.k) (hr : Continuous P.r) (hkp : ∀ t, 0 < P.k t)
    (R : Plane) (hR : R ∈ P.domain) (t : ℝ) (ht : t ∈ Ioo 0 Θ)
    (hactive : inner ℝ (perpendicular t) R=P.barrier t) :
    R=P.point t+(P.barrier t/P.k t) • P.normal t := by
  have hs := active_barrier_slope P hk hr hkp R hR t ⟨ht.1.le,ht.2.le⟩ hactive
  have h0 := hs 0 ⟨le_rfl,P.theta_nonnegative⟩
  have hΘ := hs Θ ⟨P.theta_nonnegative,le_rfl⟩
  have he : inner ℝ (radial t) R=P.r t+P.barrier t/P.k t := by nlinarith [ht.1,ht.2]
  rw [polar_decomposition t R,he,hactive]
  rw [Profile.point,Profile.normal,normal_decomposition]
  have hk0 := (hkp t).ne'
  have hc : P.barrier t/P.k t*P.k t=P.barrier t := div_mul_cancel₀ _ hk0
  simp only [smul_add,smul_smul,hc]
  module

theorem arcProject_right (ε : ℝ) (hε : 0 < ε) (P : Profile (terminalAngle ε))
    (R : Plane) (hx : P.r 0+P.barrier 0/P.k 0 ≤ R 0)
    (hy : 0 ≤ R 1) (hW : R 1 ≤ P.barrier 0) :
    arcProject ε hε P R=P.point 0 := by
  have hrad := P.radius_positive 0 ⟨le_rfl,P.theta_nonnegative⟩
  have hk := P.curvature_positive 0 ⟨le_rfl,P.theta_nonnegative⟩
  have hj := P.barrier_nonnegative 0 ⟨le_rfl,P.theta_nonnegative⟩
  have hA : 0 ≤ R 0-P.r 0 := by have hh := div_nonneg hj hk.le; linarith
  have hB : 0 ≤ (R 0-P.r 0)*P.k 0-R 1 := by
    have hh := (div_le_iff₀ hk).mp (show P.barrier 0/P.k 0 ≤ R 0-P.r 0 by linarith)
    linarith
  apply (ConvexProjection.project_iff _ _ _ _ _ _).mpr
  refine ⟨P.point_mem_hull 0 ⟨le_rfl,P.theta_nonnegative⟩,fun w hw => ?_⟩
  have he : R-P.point 0=(R 0-P.r 0) • P.normal 0+
      ((R 0-P.r 0)*P.k 0-R 1) • vec 0 (-1) := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [Profile.initial_point,Profile.normal,Arc.normal,vec,PiLp.sub_apply] <;> ring
  rw [he,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  have hn : inner ℝ (P.normal 0) (w-P.point 0) ≤ 0 := by
    rw [inner_sub_right,normal_point_value]
    exact sub_nonpos.mpr (P.hull_support 0 ⟨le_rfl,P.theta_nonnegative⟩ w hw)
  have hb : inner ℝ (vec 0 (-1)) (w-P.point 0) ≤ 0 := by
    rw [inner_sub_right,inner_vec_left,P.initial_point,vec_inner]
    have hh := (hull_subset_cone ε hε P hw).1
    linarith
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hA hn) (mul_nonpos_of_nonneg_of_nonpos hB hb)

end
end SilverAudit.Arc
