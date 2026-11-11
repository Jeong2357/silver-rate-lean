-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ArcPlaneSlices

namespace SilverAudit.Arc
open Set
noncomputable section

theorem unit_mem_hull (ε : ℝ) (hε : 0 < ε) (P : Profile (terminalAngle ε)) (hc : 1 ≤ P.r 0) :
    vec 1 0 ∈ P.hull := by
  have hpos : 0 < P.r 0 := P.radius_positive 0 ⟨le_rfl,P.theta_nonnegative⟩
  apply (hull_radial ε hε P _).mpr
  refine ⟨1/P.r 0,⟨by positivity,(div_le_one hpos).mpr hc⟩,0,⟨le_rfl,P.theta_nonnegative⟩,?_⟩
  rw [P.initial_point]
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases i
  · change (1 : ℝ)=1/P.r 0*P.r 0
    field_simp
  · change (0 : ℝ)=1/P.r 0*0
    ring

theorem geometry_radius_ge_one (ε : ℝ) (hε : 0 < ε) (P : Profile (terminalAngle ε))
    (hg : Geometry ε P) : 1 ≤ P.r 0 := by
  have hn : ‖vec 0 1‖=1 := by simpa [radial] using radial_norm (Real.pi/2)
  have hi := real_inner_le_norm (vec 0 1) (P.point (terminalAngle ε))
  rw [hn,one_mul,hg.2.2.2.1,vec_inner] at hi
  norm_num at hi
  rw [← hg.2.2.2.1,P.point_norm _ ⟨P.theta_nonnegative,le_rfl⟩] at hi
  exact hi.trans (P.radius_antitone ⟨le_rfl,P.theta_nonnegative⟩ ⟨P.theta_nonnegative,le_rfl⟩ P.theta_nonnegative)

theorem projection_height (ε : ℝ) (hε : 0 < ε) (P : Profile (terminalAngle ε)) (hc : 1 ≤ P.r 0)
    (R : Plane) :
    (R-arcProject ε hε P R) 0 ≤ inner ℝ (arcProject ε hε P R) (R-arcProject ε hε P R) := by
  let v := arcProject ε hε P R
  have h := ConvexProjection.project_normal P.hull ⟨0,P.zero_mem_hull⟩
    (hull_closed ε hε P) (convex_convexHull ℝ _) R (vec 1 0) (unit_mem_hull ε hε P hc)
  change inner ℝ (R-v) (vec 1 0-v) ≤ 0 at h
  rw [inner_sub_right,real_inner_comm (vec 1 0) (R-v),inner_vec_left,
    real_inner_comm v (R-v)] at h
  linarith

theorem projection_first_bounds (ε : ℝ) (hε : 0 < ε) (P : Profile (terminalAngle ε)) (R : Plane) :
    0 ≤ (arcProject ε hε P R) 0 ∧ (arcProject ε hε P R) 0 ≤ P.r 0 := by
  let v := arcProject ε hε P R
  have hm : v ∈ P.hull := ConvexProjection.project_mem _ _ _ _ R
  have hcone := hull_subset_cone ε hε P hm
  have h0 : 0 ≤ v 0 := (mul_nonneg hε.le hcone.1).trans hcone.2
  have hh := real_inner_le_norm (radial 0) v
  rw [radial_norm,one_mul,radial,inner_vec_left] at hh
  simpa using And.intro h0 (hh.trans (hull_norm_bound ε hε P v hm))

end
end SilverAudit.Arc
