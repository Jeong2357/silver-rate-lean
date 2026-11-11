-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ArcDomainInverse

namespace SilverAudit.Arc
open Set
noncomputable section
set_option maxHeartbeats 800000

theorem normal_arc_slope {Θ : ℝ} (P : Profile Θ) (Z : Plane) (t : ℝ) (ht : t ∈ Icc 0 Θ)
    (hn : ∀ w ∈ P.hull, inner ℝ Z (w-P.point t) ≤ 0) :
    ∀ s ∈ Icc 0 Θ,
      (P.r t*(inner ℝ Z (perpendicular t)-P.k t*inner ℝ Z (radial t)))*(s-t) ≤ 0 := by
  let F := fun s => inner ℝ Z (P.point s)
  have he : F=(fun s => P.r s*(Real.cos s*Z 0+Real.sin s*Z 1)) := by
    funext s
    dsimp [F,Profile.point]
    rw [real_inner_smul_right,real_inner_comm,radial,inner_vec_left]
  have hd : HasDerivAt F
      (P.r t*(inner ℝ Z (perpendicular t)-P.k t*inner ℝ Z (radial t))) t := by
    rw [he]
    have h := (P.radius_derivative t ht).mul
      (((Real.hasDerivAt_cos t).mul_const (Z 0)).add ((Real.hasDerivAt_sin t).mul_const (Z 1)))
    convert! h using 1
    rw [real_inner_comm (perpendicular t) Z,real_inner_comm (radial t) Z,perpendicular,radial,
      inner_vec_left,inner_vec_left]
    dsimp only [Pi.add_apply]
    ring
  have hm : IsMaxOn F (Icc 0 Θ) t := by
    intro s hs
    have hh := hn (P.point s) (P.point_mem_hull s hs)
    rw [inner_sub_right] at hh
    exact sub_nonpos.mp hh
  intro s hs
  have h := hm.localize.hasFDerivWithinAt_nonpos hd.hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc (0 : ℝ) Θ).segment_subset ht hs))
  change (s-t)*(P.r t*(inner ℝ Z (perpendicular t)-P.k t*inner ℝ Z (radial t))) ≤ 0 at h
  simpa only [mul_comm] using h

theorem normal_arc_radial_nonnegative {Θ : ℝ} (P : Profile Θ) (Z : Plane) (t : ℝ)
    (ht : t ∈ Icc 0 Θ) (hn : ∀ w ∈ P.hull, inner ℝ Z (w-P.point t) ≤ 0) :
    0 ≤ inner ℝ Z (radial t) := by
  have hh := hn 0 P.zero_mem_hull
  rw [zero_sub,inner_neg_right,Profile.point,real_inner_smul_right] at hh
  have hr := P.radius_positive t ht
  nlinarith

theorem normal_arc_interior {Θ : ℝ} (P : Profile Θ) (Z : Plane) (t : ℝ)
    (ht : t ∈ Ioo 0 Θ) (hn : ∀ w ∈ P.hull, inner ℝ Z (w-P.point t) ≤ 0) :
    ∃ a : ℝ, 0 ≤ a ∧ Z=a • P.normal t := by
  have htt : t ∈ Icc 0 Θ := ⟨ht.1.le,ht.2.le⟩
  have hs := normal_arc_slope P Z t htt hn
  have h0 := hs 0 ⟨le_rfl,P.theta_nonnegative⟩
  have hΘ := hs Θ ⟨P.theta_nonnegative,le_rfl⟩
  have hr := P.radius_positive t htt
  have he : inner ℝ Z (perpendicular t)=P.k t*inner ℝ Z (radial t) := by
    have hh : P.r t*(inner ℝ Z (perpendicular t)-P.k t*inner ℝ Z (radial t))=0 := by nlinarith [ht.1,ht.2]
    have := (mul_eq_zero.mp hh).resolve_left hr.ne'
    exact sub_eq_zero.mp this
  refine ⟨inner ℝ Z (radial t),normal_arc_radial_nonnegative P Z t htt hn,?_⟩
  have hp := polar_decomposition t Z
  rw [real_inner_comm Z (radial t),real_inner_comm Z (perpendicular t),he] at hp
  calc
    Z=inner ℝ Z (radial t) • radial t+(P.k t*inner ℝ Z (radial t)) • perpendicular t := hp
    _ = inner ℝ Z (radial t) • P.normal t := by rw [Profile.normal,normal_decomposition]; module

theorem normal_terminal_zero (ε : ℝ) (hε : 0 < ε) (P : Profile (terminalAngle ε))
    (R Z : Plane) (hcone : R ∈ cone ε) (he : Z=R-P.point (terminalAngle ε))
    (hn : ∀ w ∈ P.hull, inner ℝ Z (w-P.point (terminalAngle ε)) ≤ 0) : Z=0 := by
  have ht : terminalAngle ε ∈ Icc (0 : ℝ) (terminalAngle ε) := ⟨P.theta_nonnegative,le_rfl⟩
  have hΘ := (terminalAngle_bounds ε hε).1
  have hA := normal_arc_radial_nonnegative P Z _ ht hn
  have hs := normal_arc_slope P Z _ ht hn 0 ⟨le_rfl,P.theta_nonnegative⟩
  have hr := P.radius_positive _ ht
  have hk := P.curvature_positive _ ht
  have hB : inner ℝ Z (perpendicular (terminalAngle ε)) ≤ 0 := by
    rw [he,inner_sub_left,Profile.point,real_inner_smul_left,real_inner_comm (perpendicular _) (radial _),perpendicular_radial,mul_zero,sub_zero,
      real_inner_comm (perpendicular _) R,perpendicular,inner_vec_left]
    have hb := terminal_sector_boundary ε hε
    have hc : 0 ≤ Real.sin (terminalAngle ε) := (Real.sin_arctan_pos.mpr (by positivity)).le
    have hh := mul_le_mul_of_nonneg_left hcone.2 hc
    linear_combination hh-R 1*hb
  have hB' : 0 ≤ inner ℝ Z (perpendicular (terminalAngle ε))-P.k (terminalAngle ε)*inner ℝ Z (radial (terminalAngle ε)) := by
    have hh : (P.r (terminalAngle ε)*terminalAngle ε)*
        (P.k (terminalAngle ε)*inner ℝ Z (radial (terminalAngle ε))-inner ℝ Z (perpendicular (terminalAngle ε))) ≤ 0 := by
      nlinarith [hs]
    have := nonpos_of_mul_nonpos_right hh (mul_pos hr hΘ)
    linarith
  have ha : inner ℝ Z (radial (terminalAngle ε))=0 := by nlinarith
  have hb : inner ℝ Z (perpendicular (terminalAngle ε))=0 := by nlinarith
  have hh := polar_decomposition (terminalAngle ε) Z
  rw [real_inner_comm Z (radial _),real_inner_comm Z (perpendicular _),ha,hb,zero_smul,zero_smul,add_zero] at hh
  exact hh

end
end SilverAudit.Arc
