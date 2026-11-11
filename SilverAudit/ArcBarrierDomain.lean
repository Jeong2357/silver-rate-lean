-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ArcDomainIntegral

namespace SilverAudit.Arc
open Set
noncomputable section
set_option maxHeartbeats 800000

def perpendicular (t : ℝ) : Plane := vec (-Real.sin t) (Real.cos t)
def Profile.barrier {Θ : ℝ} (P : Profile Θ) : ℝ → ℝ := domainIntegral P.k P.r Θ
def Profile.domain {Θ : ℝ} (P : Profile Θ) : Set Plane :=
  {R | 0 ≤ R 0 ∧ 0 ≤ R 1 ∧ ∀ t ∈ Icc 0 Θ, inner ℝ (perpendicular t) R ≤ P.barrier t}

theorem perpendicular_radial (t : ℝ) : inner ℝ (perpendicular t) (radial t)=0 := by
  rw [perpendicular,radial,vec_inner]
  ring

theorem perpendicular_inner_derivative (R : Plane) (t : ℝ) :
    HasDerivAt (fun s => inner ℝ (perpendicular s) R) (-inner ℝ (radial t) R) t := by
  have he : (fun s => inner ℝ (perpendicular s) R)=
      (fun s => -Real.sin s*R 0+Real.cos s*R 1) := funext (fun s => inner_vec_left _ _ R)
  rw [he]
  have h := ((Real.hasDerivAt_sin t).neg.mul_const (R 0)).add
    ((Real.hasDerivAt_cos t).mul_const (R 1))
  convert! h using 1
  rw [radial,inner_vec_left]
  ring

theorem Profile.barrier_nonnegative {Θ : ℝ} (P : Profile Θ) (t : ℝ) (ht : t ∈ Icc 0 Θ) :
    0 ≤ P.barrier t := domainIntegral_nonnegative P.k P.r Θ t ht.2
      (fun s hs => (P.radius_positive s ⟨ht.1.trans hs.1,hs.2⟩).le)

theorem Profile.barrier_terminal {Θ : ℝ} (P : Profile Θ) : P.barrier Θ=0 :=
  domainIntegral_terminal P.k P.r Θ

theorem Profile.domain_zero {Θ : ℝ} (P : Profile Θ) : (0 : Plane) ∈ P.domain := by
  refine ⟨le_rfl,le_rfl,fun t ht => ?_⟩
  simpa using P.barrier_nonnegative t ht

theorem Profile.domain_closed {Θ : ℝ} (P : Profile Θ) : IsClosed P.domain := by
  have hc0 : IsClosed {R : Plane | 0 ≤ R 0} := isClosed_le continuous_const (PiLp.continuous_apply _ _ _)
  have hc1 : IsClosed {R : Plane | 0 ≤ R 1} := isClosed_le continuous_const (PiLp.continuous_apply _ _ _)
  have hc2 : IsClosed {R : Plane | ∀ t ∈ Icc 0 Θ, inner ℝ (perpendicular t) R ≤ P.barrier t} := by
    simp only [setOf_forall]
    apply isClosed_iInter
    intro t
    apply isClosed_iInter
    intro ht
    exact isClosed_le (innerSL ℝ (perpendicular t)).continuous continuous_const
  exact hc0.inter (hc1.inter hc2)

theorem Profile.domain_convex {Θ : ℝ} (P : Profile Θ) : Convex ℝ P.domain := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_,?_,fun t ht => ?_⟩
  · simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
  · simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1)
  · rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    have h1 := mul_le_mul_of_nonneg_left (hx.2.2 t ht) ha
    have h2 := mul_le_mul_of_nonneg_left (hy.2.2 t ht) hb
    have he : (a+b)*P.barrier t=P.barrier t := by rw [hab,one_mul]
    nlinarith

theorem Profile.domain_height {Θ : ℝ} (P : Profile Θ) (R : Plane) (hR : R ∈ P.domain) :
    R 1 ≤ P.barrier 0 := by
  have h := hR.2.2 0 ⟨le_rfl,P.theta_nonnegative⟩
  simpa [perpendicular,inner_vec_left] using h

theorem domain_subset_cone (ε : ℝ) (hε : 0 < ε) (P : Profile (terminalAngle ε)) :
    P.domain ⊆ cone ε := by
  intro R hR
  refine ⟨hR.2.1,?_⟩
  have h := hR.2.2 (terminalAngle ε) ⟨P.theta_nonnegative,le_rfl⟩
  rw [P.barrier_terminal,perpendicular,inner_vec_left] at h
  have hb := terminal_sector_boundary ε hε
  have hs : 0 < Real.sin (terminalAngle ε) := Real.sin_arctan_pos.mpr (by positivity)
  have hm : Real.sin (terminalAngle ε)*(ε*R 1-R 0) ≤ 0 := by
    linear_combination h+R 1*hb
  rw [mul_comm] at hm
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hm hs)

theorem Profile.domain_terminal {Θ : ℝ} (P : Profile Θ)
    (hk : Continuous P.k) (hr : Continuous P.r) (hkp : ∀ t, 0 < P.k t)
    (hc : 0 ≤ (P.point Θ) 0 ∧ 0 ≤ (P.point Θ) 1) : P.point Θ ∈ P.domain := by
  refine ⟨hc.1,hc.2,fun t ht => ?_⟩
  let R := P.point Θ
  let F := fun s => inner ℝ (perpendicular s) R-P.barrier s
  have hd (s : ℝ) : HasDerivAt F
      (-inner ℝ (radial s) R+P.r s+P.barrier s/P.k s) s := by
    have h := (perpendicular_inner_derivative R s).sub (domainIntegral_derivative P.k P.r hk hr hkp Θ s)
    convert! h using 1
    dsimp [Profile.barrier]
    ring
  have hm : MonotoneOn F (Icc (0 : ℝ) Θ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) Θ)
      (fun s hs => (hd s).continuousAt.continuousWithinAt)
      (fun s hs => (hd s).differentiableAt.differentiableWithinAt)
    intro s hs
    rw [(hd s).deriv]
    have hss := interior_subset hs
    have hn : inner ℝ (radial s) R ≤ P.r s := by
      have hi := real_inner_le_norm (radial s) R
      rw [radial_norm,one_mul,P.point_norm Θ ⟨P.theta_nonnegative,le_rfl⟩] at hi
      exact hi.trans (P.radius_antitone hss ⟨P.theta_nonnegative,le_rfl⟩ hss.2)
    have hj := div_nonneg (P.barrier_nonnegative s hss) (hkp s).le
    linarith
  have hf := hm ht ⟨P.theta_nonnegative,le_rfl⟩ ht.2
  have hend : F Θ=0 := by
    dsimp [F,R]
    rw [P.barrier_terminal,Profile.point,real_inner_smul_right,perpendicular_radial,mul_zero,sub_zero]
  rw [hend] at hf
  exact sub_nonpos.mp hf

end
end SilverAudit.Arc
