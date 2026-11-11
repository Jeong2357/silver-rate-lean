-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ArcHull
import SilverAudit.ProjectionPotential

namespace SilverAudit.Arc
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 800000

theorem supporting_frontier {K : Set Plane} (hK : IsClosed K) (x : Plane) (hx : x ∈ K)
    (L : Plane →L[ℝ] ℝ) (hL : L ≠ 0) (hs : ∀ y ∈ K, L y ≤ L x) : x ∈ frontier K := by
  rw [hK.frontier_eq]
  refine ⟨hx,fun hi => ?_⟩
  have hm : IsMaxOn L K x := hs
  exact hL ((hm.isLocalMax (mem_interior_iff_mem_nhds.mp hi)).hasFDerivAt_eq_zero L.hasFDerivAt)

theorem Profile.point_frontier (ε : ℝ) (hε : 0 < ε) (P : Profile (terminalAngle ε))
    (t : ℝ) (ht : t ∈ Icc 0 (terminalAngle ε)) : P.point t ∈ frontier P.hull := by
  have he : inner ℝ (P.normal t) (P.point t)=P.r t := by
    rw [Profile.point,real_inner_smul_right]
    change P.r t*inner ℝ (Arc.normal (P.k t) t) (radial t)=P.r t
    rw [normal_self_radial,mul_one]
  apply supporting_frontier (hull_closed ε hε P) (P.point t) (P.point_mem_hull t ht)
    (innerSL ℝ (P.normal t))
  · intro hz
    have h := congrArg (fun L : Plane →L[ℝ] ℝ => L (radial t)) hz
    change inner ℝ (Arc.normal (P.k t) t) (radial t)=0 at h
    rw [normal_self_radial] at h
    norm_num at h
  · intro y hy
    change inner ℝ (P.normal t) y ≤ inner ℝ (P.normal t) (P.point t)
    rw [he]
    exact P.hull_support t ht y hy

def polarAngle (v : Plane) : ℝ := Real.arctan (v 1/v 0)
def polarRadius (v : Plane) : ℝ := v 0/Real.cos (polarAngle v)

theorem polar_representation (v : Plane) (hx : 0 < v 0) : v=polarRadius v • radial (polarAngle v) := by
  have hc : 0 < Real.cos (polarAngle v) := Real.cos_arctan_pos _
  have ht : Real.sin (polarAngle v)/Real.cos (polarAngle v)=v 1/v 0 := by
    rw [← Real.tan_eq_sin_div_cos]
    exact Real.tan_arctan _
  have hh := (div_eq_div_iff hc.ne' hx.ne').mp ht
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases i
  · change v 0=v 0/Real.cos (polarAngle v)*Real.cos (polarAngle v)
    field_simp
  · change v 1=v 0/Real.cos (polarAngle v)*Real.sin (polarAngle v)
    field_simp
    nlinarith

theorem polarAngle_radial (t r : ℝ) (hr : 0 < r) (ht : t ∈ Ioo (-(Real.pi/2)) (Real.pi/2)) :
    polarAngle (r • radial t)=t := by
  have hc := Real.cos_pos_of_mem_Ioo ht
  change Real.arctan ((r*Real.sin t)/(r*Real.cos t))=t
  rw [mul_div_mul_left _ _ hr.ne',← Real.tan_eq_sin_div_cos,Real.arctan_tan ht.1 ht.2]

theorem polarRadius_radial (t r : ℝ) (hr : 0 < r) (ht : t ∈ Ioo (-(Real.pi/2)) (Real.pi/2)) :
    polarRadius (r • radial t)=r := by
  rw [polarRadius,polarAngle_radial t r hr ht]
  change r*Real.cos t/Real.cos t=r
  exact mul_div_cancel_right₀ r (Real.cos_pos_of_mem_Ioo ht).ne'

theorem continuousAt_polarAngle (v : Plane) (hx : v 0 ≠ 0) : ContinuousAt polarAngle v := by
  unfold polarAngle
  fun_prop (disch := assumption)

theorem continuousAt_polarRadius (v : Plane) (hx : v 0 ≠ 0) : ContinuousAt polarRadius v := by
  have hc : Real.cos (polarAngle v) ≠ 0 := (Real.cos_arctan_pos _).ne'
  exact (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).continuousAt.div
    (Real.continuous_cos.continuousAt.comp (continuousAt_polarAngle v hx)) hc

theorem radial_interior (ε : ℝ) (hε : 0 < ε) (P : Profile (terminalAngle ε))
    (a t : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo 0 (terminalAngle ε)) :
    a • P.point t ∈ interior P.hull := by
  let v := a • P.point t
  have htt : t ∈ Icc 0 (terminalAngle ε) := ⟨ht.1.le,ht.2.le⟩
  have hpi : t ∈ Ioo (-(Real.pi/2)) (Real.pi/2) :=
    ⟨by linarith [ht.1,Real.pi_pos],ht.2.trans (terminalAngle_bounds ε hε).2⟩
  have hr := P.radius_positive t htt
  have hav : 0 < a*P.r t := mul_pos ha.1 hr
  have he : v=(a*P.r t) • radial t := by simp only [v,Profile.point,smul_smul]
  have hx : 0 < v 0 := by rw [he]; change 0 < (a*P.r t)*Real.cos t; exact mul_pos hav (Real.cos_pos_of_mem_Ioo hpi)
  have hangle : polarAngle v=t := by rw [he,polarAngle_radial t _ hav hpi]
  have hradius : polarRadius v=a*P.r t := by rw [he,polarRadius_radial t _ hav hpi]
  have hless : polarRadius v < P.r (polarAngle v) := by rw [hangle,hradius]; nlinarith [ha.2]
  have harg := continuousAt_polarAngle v hx.ne'
  have hrad := continuousAt_polarRadius v hx.ne'
  have hprof : ContinuousAt P.r (polarAngle v) := by
    rw [hangle]
    exact (P.radius_derivative t htt).continuousAt
  have h1 : ∀ᶠ w in nhds v, 0 < w 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).continuousAt.eventually (isOpen_Ioi.mem_nhds hx)
  have h2 : ∀ᶠ w in nhds v, polarAngle w ∈ Ioo 0 (terminalAngle ε) :=
    harg.eventually (isOpen_Ioo.mem_nhds (hangle.symm ▸ ht))
  have h3 : ∀ᶠ w in nhds v, polarRadius w < P.r (polarAngle w) :=
    (hprof.comp harg).sub hrad |>.eventually (isOpen_Ioi.mem_nhds (sub_pos.mpr hless)) |>.mono
      (fun w hw => sub_pos.mp hw)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [h1,h2,h3] with w hwx hwt hwr
  have hc : 0 < Real.cos (polarAngle w) := Real.cos_arctan_pos _
  have hρ : 0 < polarRadius w := div_pos hwx hc
  have hrt := P.radius_positive (polarAngle w) ⟨hwt.1.le,hwt.2.le⟩
  apply (hull_radial ε hε P w).mpr
  refine ⟨polarRadius w/P.r (polarAngle w),⟨(div_pos hρ hrt).le,
    (div_le_one hrt).mpr hwr.le⟩,polarAngle w,⟨hwt.1.le,hwt.2.le⟩,?_⟩
  rw [Profile.point,smul_smul,div_mul_cancel₀ _ hrt.ne']
  exact polar_representation w hwx

theorem vec_eta (v : Plane) : vec (v 0) (v 1)=v := by
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases i <;> rfl

theorem inner_vec_left (a b : ℝ) (v : Plane) : inner ℝ (vec a b) v=a*v 0+b*v 1 := by
  conv_lhs => rhs; rw [← vec_eta v]
  exact vec_inner _ _ _ _

theorem coordinate_frontier (ε : ℝ) (hε : 0 < ε) (P : Profile (terminalAngle ε))
    (v : Plane) (hv : v ∈ P.hull) (he : v 1=0 ∨ ε*v 1=v 0) : v ∈ frontier P.hull := by
  rcases he with he | he
  · apply supporting_frontier (hull_closed ε hε P) v hv (innerSL ℝ (vec 0 (-1)))
    · intro hz
      have h := congrArg (fun L : Plane →L[ℝ] ℝ => L (vec 0 1)) hz
      change inner ℝ (vec 0 (-1)) (vec 0 1)=0 at h
      norm_num [vec_inner] at h
    · intro w hw
      change inner ℝ (vec 0 (-1)) w ≤ inner ℝ (vec 0 (-1)) v
      rw [inner_vec_left,inner_vec_left,he]
      have hh := (hull_subset_cone ε hε P hw).1
      linarith
  · apply supporting_frontier (hull_closed ε hε P) v hv (innerSL ℝ (vec (-1) ε))
    · intro hz
      have h := congrArg (fun L : Plane →L[ℝ] ℝ => L (vec 1 0)) hz
      change inner ℝ (vec (-1) ε) (vec 1 0)=0 at h
      norm_num [vec_inner] at h
    · intro w hw
      change inner ℝ (vec (-1) ε) w ≤ inner ℝ (vec (-1) ε) v
      rw [inner_vec_left,inner_vec_left]
      have hh := (hull_subset_cone ε hε P hw).2
      linarith

theorem terminal_sector_boundary (ε : ℝ) (hε : 0 < ε) :
    ε*Real.sin (terminalAngle ε)=Real.cos (terminalAngle ε) := by
  have hc : Real.cos (terminalAngle ε) ≠ 0 := (Real.cos_arctan_pos _).ne'
  have ht : Real.sin (terminalAngle ε)/Real.cos (terminalAngle ε)=1/ε := by
    rw [← Real.tan_eq_sin_div_cos]
    exact Real.tan_arctan _
  have hh := (div_eq_div_iff hc hε.ne').mp ht
  nlinarith

theorem frontier_radial (ε : ℝ) (hε : 0 < ε) (P : Profile (terminalAngle ε)) (v : Plane) :
    v ∈ frontier P.hull ↔ ∃ a ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc 0 (terminalAngle ε),
      v=a • P.point t ∧ (a=0 ∨ a=1 ∨ t=0 ∨ t=terminalAngle ε) := by
  constructor
  · intro hv
    have hh := hv
    rw [(hull_closed ε hε P).frontier_eq] at hh
    obtain ⟨a,ha,t,ht,he⟩ := (hull_radial ε hε P v).mp hh.1
    refine ⟨a,ha,t,ht,he,?_⟩
    by_contra hn
    push_neg at hn
    have hi := radial_interior ε hε P a t
      ⟨lt_of_le_of_ne ha.1 (Ne.symm hn.1),lt_of_le_of_ne ha.2 hn.2.1⟩
      ⟨lt_of_le_of_ne ht.1 (Ne.symm hn.2.2.1),lt_of_le_of_ne ht.2 hn.2.2.2⟩
    exact hh.2 (he ▸ hi)
  · rintro ⟨a,ha,t,ht,rfl,he⟩
    have hv : a • P.point t ∈ P.hull := (hull_radial ε hε P _).mpr ⟨a,ha,t,ht,rfl⟩
    rcases he with rfl | rfl | rfl | rfl
    · apply coordinate_frontier ε hε P _ hv
      left
      simp
    · simpa only [one_smul] using P.point_frontier ε hε t ht
    · apply coordinate_frontier ε hε P _ hv
      left
      change a*(P.r 0*Real.sin 0)=0
      rw [Real.sin_zero,mul_zero,mul_zero]
    · apply coordinate_frontier ε hε P _ hv
      right
      change ε*(a*(P.r (terminalAngle ε)*Real.sin (terminalAngle ε)))=
        a*(P.r (terminalAngle ε)*Real.cos (terminalAngle ε))
      linear_combination a*P.r (terminalAngle ε)*terminal_sector_boundary ε hε

end
end SilverAudit.Arc
