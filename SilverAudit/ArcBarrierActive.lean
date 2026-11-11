-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ArcBarrierProjection

namespace SilverAudit.Arc
open Set
noncomputable section
set_option maxHeartbeats 800000

theorem active_barrier_projection (ε : ℝ) (hε : 0 < ε) (P : Profile (terminalAngle ε))
    (hk : Continuous P.k) (hr : Continuous P.r) (hkp : ∀ t, 0 < P.k t)
    (R : Plane) (hR : R ∈ P.domain) (t : ℝ) (ht : t ∈ Icc 0 (terminalAngle ε))
    (hactive : inner ℝ (perpendicular t) R=P.barrier t) :
    inner ℝ (perpendicular t) (arcProject ε hε P R)=0 := by
  have hΘ := (terminalAngle_bounds ε hε).1
  by_cases ht0 : t=0
  · subst t
    have hs := active_barrier_slope P hk hr hkp R hR 0 ht hactive (terminalAngle ε) ⟨hΘ.le,le_rfl⟩
    have hX : P.r 0+P.barrier 0/P.k 0 ≤ R 0 := by
      have he : inner ℝ (radial 0) R=R 0 := by simp [radial,inner_vec_left]
      rw [he,sub_zero] at hs
      have hh := nonpos_of_mul_nonpos_left hs hΘ
      linarith
    have hW : R 1=P.barrier 0 := by simpa [perpendicular,inner_vec_left] using hactive
    rw [arcProject_right ε hε P R hX hR.2.1 hW.le,Profile.point,real_inner_smul_right,
      perpendicular_radial,mul_zero]
  · by_cases htΘ : t=terminalAngle ε
    · subst t
      have hs := active_barrier_slope P hk hr hkp R hR (terminalAngle ε) ht hactive 0 ⟨le_rfl,hΘ.le⟩
      rw [P.barrier_terminal,zero_div,add_zero,zero_sub] at hs
      have hcoef : inner ℝ (radial (terminalAngle ε)) R ≤ P.r (terminalAngle ε) := by nlinarith
      have hnonneg : 0 ≤ inner ℝ (radial (terminalAngle ε)) R := by
        rw [radial,inner_vec_left]
        exact add_nonneg (mul_nonneg (Real.cos_arctan_pos _).le hR.1)
          (mul_nonneg (Real.sin_arctan_pos.mpr (by positivity)).le hR.2.1)
      have hrad := P.radius_positive (terminalAngle ε) ⟨hΘ.le,le_rfl⟩
      have he : R=inner ℝ (radial (terminalAngle ε)) R • radial (terminalAngle ε) := by
        have hh := polar_decomposition (terminalAngle ε) R
        rw [hactive,P.barrier_terminal,zero_smul,add_zero] at hh
        exact hh
      have hmem : R ∈ P.hull := by
        apply (hull_radial ε hε P R).mpr
        refine ⟨inner ℝ (radial (terminalAngle ε)) R/P.r (terminalAngle ε),
          ⟨div_nonneg hnonneg hrad.le,(div_le_one hrad).mpr hcoef⟩,terminalAngle ε,⟨hΘ.le,le_rfl⟩,?_⟩
        rw [Profile.point,smul_smul,div_mul_cancel₀ _ hrad.ne']
        exact he
      rw [arcProject_of_mem ε hε P R hmem,hactive,P.barrier_terminal]
    · have htt : t ∈ Ioo 0 (terminalAngle ε) :=
        ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),lt_of_le_of_ne ht.2 htΘ⟩
      have he := active_barrier_interior P hk hr hkp R hR t htt hactive
      have hell : 0 ≤ P.barrier t/P.k t := div_nonneg (P.barrier_nonnegative t ht) (hkp t).le
      rw [he,arcProject_normal_ray ε hε P t _ ht hell,Profile.point,
        real_inner_smul_right,perpendicular_radial,mul_zero]

theorem arcProject_bottom (ε : ℝ) (hε : 0 < ε) (P : Profile (terminalAngle ε))
    (R : Plane) (hx : 0 ≤ R 0) (hy : R 1=0) : (arcProject ε hε P R) 1=0 := by
  have hrad := P.radius_positive 0 ⟨le_rfl,P.theta_nonnegative⟩
  have hk := P.curvature_positive 0 ⟨le_rfl,P.theta_nonnegative⟩
  by_cases hxc : R 0 ≤ P.r 0
  · have he : R=(R 0/P.r 0) • P.point 0 := by
      rw [P.initial_point]
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i
      · change R 0=R 0/P.r 0*P.r 0
        field_simp
      · change R 1=R 0/P.r 0*0
        simp [hy]
    have hmem := (hull_radial ε hε P R).mpr
      ⟨R 0/P.r 0,⟨div_nonneg hx hrad.le,(div_le_one hrad).mpr hxc⟩,
        0,⟨le_rfl,P.theta_nonnegative⟩,he⟩
    rw [arcProject_of_mem ε hε P R hmem,hy]
  · have hproject : arcProject ε hε P R=P.point 0 := by
      apply (ConvexProjection.project_iff _ _ _ _ _ _).mpr
      refine ⟨P.point_mem_hull 0 ⟨le_rfl,P.theta_nonnegative⟩,fun w hw => ?_⟩
      have hw0 : w 0 ≤ P.r 0 := by
        have h := P.hull_support 0 ⟨le_rfl,P.theta_nonnegative⟩ w hw
        have hwy := (hull_subset_cone ε hε P hw).1
        change inner ℝ (Arc.normal (P.k 0) 0) w ≤ P.r 0 at h
        simp only [Arc.normal,Real.cos_zero,Real.sin_zero,mul_zero,sub_zero,mul_one,zero_add,inner_vec_left] at h
        nlinarith [mul_nonneg hk.le hwy]
      have he : R-P.point 0=(R 0-P.r 0) • vec 1 0 := by
        rw [P.initial_point]
        apply WithLp.ofLp_injective 2
        ext i
        fin_cases i <;> simp [vec,PiLp.sub_apply,hy]
      rw [he,real_inner_smul_left,inner_sub_right,inner_vec_left,P.initial_point,vec_inner]
      have hh : 0 ≤ R 0-P.r 0 := by linarith
      have hm := mul_nonpos_of_nonneg_of_nonpos hh (sub_nonpos.mpr hw0)
      simpa using hm
    rw [hproject,P.initial_point]
    rfl

end
end SilverAudit.Arc
