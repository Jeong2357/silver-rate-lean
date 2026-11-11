-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ArcConstant

namespace SilverAudit.Arc
open Set
noncomputable section
set_option maxHeartbeats 800000

def cone (ε : ℝ) : Set Plane := {v | 0 ≤ v 1 ∧ ε*v 1 ≤ v 0}
def Profile.hull {Θ : ℝ} (P : Profile Θ) : Set Plane :=
  convexHull ℝ ({0} ∪ P.point '' Icc 0 Θ)

theorem convex_cone (ε : ℝ) : Convex ℝ (cone ε) := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ (a • x+b • y) 1 ∧ ε*(a • x+b • y) 1 ≤ (a • x+b • y) 0
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  exact ⟨by nlinarith [mul_nonneg ha hx.1,mul_nonneg hb hy.1],
    by nlinarith [mul_le_mul_of_nonneg_left hx.2 ha,mul_le_mul_of_nonneg_left hy.2 hb]⟩

theorem trig_sector (ε θ : ℝ) (hε : 0 < ε) (hθ : θ ∈ Icc 0 (terminalAngle ε)) :
    0 ≤ Real.sin θ ∧ 0 < Real.cos θ ∧ ε*Real.sin θ ≤ Real.cos θ := by
  have hmax := terminalAngle_bounds ε hε
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1,Real.pi_pos],by linarith [hθ.2]⟩
  have ht : Real.tan θ ≤ 1/ε := by
    have hh := Real.strictMonoOn_tan.monotoneOn
      (show θ ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [hθ.1,Real.pi_pos],by linarith [hθ.2]⟩)
      (show terminalAngle ε ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [Real.pi_pos],hmax.2⟩) hθ.2
    simpa only [terminalAngle,Real.tan_arctan] using hh
  rw [Real.tan_eq_sin_div_cos,div_le_div_iff₀ hc hε] at ht
  refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2,Real.pi_pos]),hc,?_⟩
  nlinarith

theorem point_in_cone (ε : ℝ) (hε : 0 < ε) (P : Profile (terminalAngle ε))
    (t : ℝ) (ht : t ∈ Icc 0 (terminalAngle ε)) : P.point t ∈ cone ε := by
  have h := trig_sector ε t hε ht
  have hr := (P.radius_positive t ht).le
  change 0 ≤ P.r t*Real.sin t ∧ ε*(P.r t*Real.sin t) ≤ P.r t*Real.cos t
  exact ⟨mul_nonneg hr h.1,by nlinarith [mul_le_mul_of_nonneg_left h.2.2 hr]⟩

theorem Profile.zero_mem_hull {Θ : ℝ} (P : Profile Θ) : 0 ∈ P.hull :=
  subset_convexHull ℝ _ (Or.inl (mem_singleton 0))

theorem Profile.point_mem_hull {Θ : ℝ} (P : Profile Θ) (t : ℝ) (ht : t ∈ Icc 0 Θ) :
    P.point t ∈ P.hull := subset_convexHull ℝ _ (Or.inr ⟨t,ht,rfl⟩)

theorem Profile.hull_support {Θ : ℝ} (P : Profile Θ) (t : ℝ) (ht : t ∈ Icc 0 Θ)
    (v : Plane) (hv : v ∈ P.hull) : inner ℝ (P.normal t) v ≤ P.r t := by
  apply convexHull_min (t := {w | inner ℝ (P.normal t) w ≤ P.r t}) _ _ hv
  · intro w hw
    rcases hw with hw | ⟨s,hs,rfl⟩
    · rcases mem_singleton_iff.mp hw with rfl
      simpa using (P.radius_positive t ht).le
    · have h := P.support t s ht hs
      have he : inner ℝ (P.normal t) (P.point t)=P.r t := by
        rw [Profile.point,real_inner_smul_right]
        change P.r t*inner ℝ (Arc.normal (P.k t) t) (radial t)=P.r t
        rw [normal_self_radial,mul_one]
      rw [inner_sub_right,he] at h
      exact sub_nonpos.mp h
  · intro x hx y hy a b ha hb hab
    change inner ℝ (P.normal t) (a • x+b • y) ≤ P.r t
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    have h1 := mul_le_mul_of_nonneg_left hx ha
    have h2 := mul_le_mul_of_nonneg_left hy hb
    have he : (a+b)*P.r t=P.r t := by rw [hab,one_mul]
    nlinarith

theorem hull_subset_cone (ε : ℝ) (hε : 0 < ε) (P : Profile (terminalAngle ε)) :
    P.hull ⊆ cone ε := by
  apply convexHull_min _ (convex_cone ε)
  intro v hv
  rcases hv with hv | ⟨t,ht,rfl⟩
  · rcases mem_singleton_iff.mp hv with rfl
    exact ⟨le_rfl,by simp⟩
  · exact point_in_cone ε hε P t ht

theorem cone_polar (ε : ℝ) (hε : 0 < ε) (v : Plane) (hv : v ∈ cone ε) (hv0 : v ≠ 0) :
    ∃ t ∈ Icc 0 (terminalAngle ε), ∃ r : ℝ, 0 < r ∧ v=r • radial t := by
  have hx : 0 < v 0 := by
    have hx0 : 0 ≤ v 0 := (mul_nonneg hε.le hv.1).trans hv.2
    by_contra hn
    have hxz : v 0=0 := le_antisymm (le_of_not_gt hn) hx0
    have hyz : v 1=0 := by nlinarith [hv.1,hv.2]
    apply hv0
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> assumption
  let t := Real.arctan (v 1/v 0)
  have ht0 : 0 ≤ t := Real.arctan_nonneg.mpr (div_nonneg hv.1 hx.le)
  have hratio : v 1/v 0 ≤ 1/ε := by
    apply (div_le_div_iff₀ hx hε).mpr
    nlinarith [hv.2]
  have ht : t ≤ terminalAngle ε := Real.arctan_le_arctan_iff.mpr hratio
  have hcos : 0 < Real.cos t := Real.cos_arctan_pos _
  refine ⟨t,⟨ht0,ht⟩,v 0/Real.cos t,div_pos hx hcos,?_⟩
  have htan : Real.sin t/Real.cos t=v 1/v 0 := by rw [← Real.tan_eq_sin_div_cos]; exact Real.tan_arctan _
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases i
  · change v 0=(v 0/Real.cos t)*Real.cos t
    field_simp
  · change v 1=(v 0/Real.cos t)*Real.sin t
    have h := (div_eq_div_iff hcos.ne' hx.ne').mp htan
    field_simp
    nlinarith

theorem hull_radial (ε : ℝ) (hε : 0 < ε) (P : Profile (terminalAngle ε)) (v : Plane) :
    v ∈ P.hull ↔ ∃ a ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc 0 (terminalAngle ε), v=a • P.point t := by
  constructor
  · intro hv
    by_cases hz : v=0
    · exact ⟨0,by simp,0,⟨le_rfl,(terminalAngle_bounds ε hε).1.le⟩,by simp [hz]⟩
    obtain ⟨t,ht,r,hr,he⟩ := cone_polar ε hε v (hull_subset_cone ε hε P hv) hz
    have hbound := P.hull_support t ht v hv
    rw [he,real_inner_smul_right] at hbound
    change r*inner ℝ (normal (P.k t) t) (radial t) ≤ P.r t at hbound
    rw [normal_self_radial,mul_one] at hbound
    have hrad := P.radius_positive t ht
    refine ⟨r/P.r t,⟨(div_pos hr hrad).le,(div_le_one hrad).mpr hbound⟩,t,ht,?_⟩
    rw [he,Profile.point,smul_smul,div_mul_cancel₀ _ hrad.ne']
  · rintro ⟨a,ha,t,ht,rfl⟩
    have h := (convex_convexHull ℝ _ ) P.zero_mem_hull (P.point_mem_hull t ht)
      (sub_nonneg.mpr ha.2) ha.1 (by ring : 1-a+a=1)
    simpa only [Profile.hull,smul_zero,zero_add] using h

theorem hull_norm_bound (ε : ℝ) (hε : 0 < ε) (P : Profile (terminalAngle ε))
    (v : Plane) (hv : v ∈ P.hull) : ‖v‖ ≤ P.r 0 := by
  obtain ⟨a,ha,t,ht,rfl⟩ := (hull_radial ε hε P v).mp hv
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha.1,P.point_norm t ht]
  exact (mul_le_of_le_one_left (P.radius_positive t ht).le ha.2).trans
    (P.radius_antitone ⟨le_rfl,P.theta_nonnegative⟩ ht ht.1)

theorem continuous_radial : Continuous radial := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin

theorem Profile.point_continuousAt {Θ : ℝ} (P : Profile Θ) (t : ℝ) (ht : t ∈ Icc 0 Θ) :
    ContinuousAt P.point t :=
  (P.radius_derivative t ht).continuousAt.smul continuous_radial.continuousAt

theorem hull_compact (ε : ℝ) (hε : 0 < ε) (P : Profile (terminalAngle ε)) : IsCompact P.hull := by
  have he : P.hull=(fun p : ℝ × ℝ => p.1 • P.point p.2) '' (Icc (0 : ℝ) 1 ×ˢ Icc 0 (terminalAngle ε)) := by
    ext v
    rw [hull_radial ε hε P]
    constructor
    · rintro ⟨a,ha,t,ht,rfl⟩
      exact ⟨(a,t),⟨ha,ht⟩,rfl⟩
    · rintro ⟨⟨a,t⟩,⟨ha,ht⟩,rfl⟩
      exact ⟨a,ha,t,ht,rfl⟩
  rw [he]
  apply (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
  intro p hp
  exact (continuousAt_fst.smul ((P.point_continuousAt p.2 hp.2).comp continuousAt_snd)).continuousWithinAt

theorem hull_closed (ε : ℝ) (hε : 0 < ε) (P : Profile (terminalAngle ε)) : IsClosed P.hull :=
  (hull_compact ε hε P).isClosed

theorem constant_normal_coordinates (k ε : ℝ) (hk : 0 < k) (hkε : k < ε)
    (θ : ℝ) (hθ : θ ∈ Icc 0 (terminalAngle ε)) :
    0 < (normal k θ) 0 ∧ (normal k θ) 0 ≤ 1 ∧ 0 ≤ (normal k θ) 1 := by
  have hε : 0 < ε := hk.trans hkε
  have h := trig_sector ε θ hε hθ
  have hm : k*Real.sin θ < Real.cos θ := by
    by_cases hz : Real.sin θ=0
    · rw [hz,mul_zero]; exact h.2.1
    · exact (mul_lt_mul_of_pos_right hkε (lt_of_le_of_ne h.1 (Ne.symm hz))).trans_le h.2.2
  change 0 < Real.cos θ-k*Real.sin θ ∧ Real.cos θ-k*Real.sin θ ≤ 1 ∧
    0 ≤ Real.sin θ+k*Real.cos θ
  exact ⟨sub_pos.mpr hm,by nlinarith [Real.cos_le_one θ,mul_nonneg hk.le h.1],
    add_nonneg h.1 (mul_nonneg hk.le h.2.1.le)⟩

end
end SilverAudit.Arc
