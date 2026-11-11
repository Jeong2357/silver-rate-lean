-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ArcProjectionOrder

namespace SilverAudit.Arc
open Set
noncomputable section
set_option maxHeartbeats 800000

theorem inner_coordinates (x y : Plane) : inner ℝ x y=x 0*y 0+x 1*y 1 := by
  conv_lhs => lhs; rw [← vec_eta x]
  exact inner_vec_left _ _ _

theorem normal_bottom_nonnegative (R p : Plane) (hR0 : 0 ≤ R 0) (hR1 : 0 ≤ R 1)
    (hp0 : 0 ≤ p 0) (hp1 : p 1=0) (hn : inner ℝ (R-p) (0-p) ≤ 0) :
    0 ≤ (R-p) 0 ∧ 0 ≤ (R-p) 1 := by
  have h0 := hn
  rw [inner_coordinates] at h0
  simp only [PiLp.sub_apply,PiLp.neg_apply,PiLp.zero_apply,hp1,sub_zero,zero_sub,mul_zero,add_zero,neg_zero] at h0
  constructor
  · change 0 ≤ R 0-p 0
    by_cases hp : p 0=0
    · simpa [hp] using hR0
    · have hh : 0 < p 0 := lt_of_le_of_ne hp0 (Ne.symm hp)
      nlinarith
  · change 0 ≤ R 1-p 1
    simpa [hp1] using hR1

theorem cone_perpendicular_nonpos (ε : ℝ) (hε : 0 < ε) (R : Plane) (hc : R ∈ cone ε) :
    inner ℝ R (perpendicular (terminalAngle ε)) ≤ 0 := by
  rw [real_inner_comm (perpendicular _) R,perpendicular,inner_vec_left]
  have hb := terminal_sector_boundary ε hε
  have hs : 0 ≤ Real.sin (terminalAngle ε) := (Real.sin_arctan_pos.mpr (by positivity)).le
  have hh := mul_le_mul_of_nonneg_left hc.2 hs
  linear_combination hh-R 1*hb

theorem normal_terminal_spoke_zero (ε : ℝ) (hε : 0 < ε) (P : Profile (terminalAngle ε))
    (R Z : Plane) (hc : R ∈ cone ε) (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1)
    (he : Z=R-a • P.point (terminalAngle ε))
    (hn : ∀ w ∈ P.hull, inner ℝ Z (w-a • P.point (terminalAngle ε)) ≤ 0) : Z=0 := by
  have ht : terminalAngle ε ∈ Icc (0 : ℝ) (terminalAngle ε) := ⟨P.theta_nonnegative,le_rfl⟩
  have hr := P.radius_positive _ ht
  have h0 := hn 0 P.zero_mem_hull
  have h1 := hn (P.point (terminalAngle ε)) (P.point_mem_hull _ ht)
  rw [zero_sub,inner_neg_right,real_inner_smul_right] at h0
  rw [inner_sub_right,real_inner_smul_right] at h1
  have hp : inner ℝ Z (P.point (terminalAngle ε))=0 := by nlinarith [ha.1,ha.2]
  have hA : inner ℝ Z (radial (terminalAngle ε))=0 := by
    rw [Profile.point,real_inner_smul_right] at hp
    exact (mul_eq_zero.mp hp).resolve_left hr.ne'
  have hB : inner ℝ Z (perpendicular (terminalAngle ε)) ≤ 0 := by
    rw [he,inner_sub_left,real_inner_smul_left,Profile.point,real_inner_smul_left,
      real_inner_comm (perpendicular _) (radial _),perpendicular_radial,mul_zero,mul_zero,sub_zero]
    exact cone_perpendicular_nonpos ε hε R hc
  have hz0 : Z 0 ≤ 0 := by
    have hh := hn (P.point 0) (P.point_mem_hull 0 ⟨le_rfl,P.theta_nonnegative⟩)
    rw [inner_sub_right,real_inner_smul_right,hp,mul_zero,sub_zero,P.initial_point,
      inner_coordinates] at hh
    have hc0 := P.radius_positive 0 ⟨le_rfl,P.theta_nonnegative⟩
    change Z 0*P.r 0+Z 1*0 ≤ 0 at hh
    nlinarith
  have hdecomp := polar_decomposition (terminalAngle ε) Z
  rw [real_inner_comm Z (radial _),real_inner_comm Z (perpendicular _),hA,zero_smul,zero_add] at hdecomp
  have hs : 0 < Real.sin (terminalAngle ε) := Real.sin_arctan_pos.mpr (by positivity)
  have hz : Z 0=inner ℝ Z (perpendicular (terminalAngle ε))*(-Real.sin (terminalAngle ε)) := by
    have hh := congrArg (fun x : Plane => x 0) hdecomp
    exact hh
  have hb : inner ℝ Z (perpendicular (terminalAngle ε))=0 := by nlinarith
  simpa only [hb,zero_smul] using hdecomp

theorem projection_coordinate_order (ε : ℝ) (hε : 0 < ε) (P : Profile (terminalAngle ε))
    (hN : ∀ t ∈ Icc 0 (terminalAngle ε), 0 ≤ P.normal t 0 ∧ 0 ≤ P.normal t 1)
    (R : Plane) (hc : R ∈ cone ε) :
    0 ≤ (R-arcProject ε hε P R) 0 ∧ 0 ≤ (R-arcProject ε hε P R) 1 := by
  let p := arcProject ε hε P R
  let Z := R-p
  have hp : p ∈ P.hull := ConvexProjection.project_mem _ _ _ _ R
  have hn : ∀ w ∈ P.hull, inner ℝ Z (w-p) ≤ 0 := ConvexProjection.project_normal _ _ _ _ R
  have hR0 : 0 ≤ R 0 := (mul_nonneg hε.le hc.1).trans hc.2
  by_cases hzero : Z=0
  · change 0 ≤ Z 0 ∧ 0 ≤ Z 1
    rw [hzero]
    exact ⟨le_rfl,le_rfl⟩
  have hfront : p ∈ frontier P.hull := by
    apply supporting_frontier (hull_closed ε hε P) p hp (innerSL ℝ Z)
    · intro hL
      have hh := congrArg (fun L : Plane →L[ℝ] ℝ => L Z) hL
      change inner ℝ Z Z=0 at hh
      rw [real_inner_self_eq_norm_sq] at hh
      exact hzero (norm_eq_zero.mp (sq_eq_zero_iff.mp hh))
    · intro w hw
      change inner ℝ Z w ≤ inner ℝ Z p
      exact sub_nonpos.mp (by simpa only [inner_sub_right] using hn w hw)
  obtain ⟨a,ha,t,ht,he,hcases⟩ := (frontier_radial ε hε P p).mp hfront
  rcases hcases with h0 | h1 | ht0 | htΘ
  · have hpp : p=0 := by rw [he,h0,zero_smul]
    change 0 ≤ (R-p) 0 ∧ 0 ≤ (R-p) 1
    simpa only [hpp,sub_zero] using And.intro hR0 hc.1
  · have hpp : p=P.point t := by rw [he,h1,one_smul]
    have hnt : ∀ w ∈ P.hull, inner ℝ Z (w-P.point t) ≤ 0 := by simpa only [← hpp] using hn
    by_cases ht0 : t=0
    · subst t
      apply normal_bottom_nonnegative R p hR0 hc.1
      · rw [hpp,P.initial_point]
        exact (P.radius_positive 0 ht).le
      · rw [hpp,P.initial_point]; rfl
      · exact hn 0 P.zero_mem_hull
    · by_cases htΘ : t=terminalAngle ε
      · subst t
        exact False.elim (hzero (normal_terminal_zero ε hε P R Z hc (by dsimp [Z]; rw [hpp]) hnt))
      · obtain ⟨b,hb,hZ⟩ := normal_arc_interior P Z t
          ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),lt_of_le_of_ne ht.2 htΘ⟩ hnt
        change 0 ≤ Z 0 ∧ 0 ≤ Z 1
        rw [hZ]
        exact ⟨mul_nonneg hb (hN t ht).1,mul_nonneg hb (hN t ht).2⟩
  · subst t
    apply normal_bottom_nonnegative R p hR0 hc.1
    · rw [he,P.initial_point]
      change 0 ≤ a*P.r 0
      exact mul_nonneg ha.1 (P.radius_positive 0 ht).le
    · rw [he,P.initial_point]
      change a*0=0
      ring
    · exact hn 0 P.zero_mem_hull
  · subst t
    by_cases ha0 : a=0
    · have hpp : p=0 := by rw [he,ha0,zero_smul]
      change 0 ≤ (R-p) 0 ∧ 0 ≤ (R-p) 1
      simpa only [hpp,sub_zero] using And.intro hR0 hc.1
    · by_cases ha1 : a=1
      · have hpp : p=P.point (terminalAngle ε) := by rw [he,ha1,one_smul]
        have hnt : ∀ w ∈ P.hull, inner ℝ Z (w-P.point (terminalAngle ε)) ≤ 0 := by simpa only [← hpp] using hn
        exact False.elim (hzero (normal_terminal_zero ε hε P R Z hc (by dsimp [Z]; rw [hpp]) hnt))
      · have hnt : ∀ w ∈ P.hull, inner ℝ Z (w-a • P.point (terminalAngle ε)) ≤ 0 := by simpa only [← he] using hn
        have hz := normal_terminal_spoke_zero ε hε P R Z hc a
          ⟨lt_of_le_of_ne ha.1 (Ne.symm ha0),lt_of_le_of_ne ha.2 ha1⟩ (by dsimp [Z]; rw [he]) hnt
        exact False.elim (hzero hz)

end
end SilverAudit.Arc
