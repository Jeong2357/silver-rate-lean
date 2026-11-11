-- SPDX-License-Identifier: GPL-3.0-only
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic

namespace SilverAudit.Arc
open Set
noncomputable section
set_option maxHeartbeats 800000

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def vec (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]
def radial (θ : ℝ) : Plane := vec (Real.cos θ) (Real.sin θ)
def normal (k θ : ℝ) : Plane :=
  vec (Real.cos θ-k*Real.sin θ) (Real.sin θ+k*Real.cos θ)
def angle (k θ : ℝ) : ℝ := θ+Real.arctan k
def normalLength (k : ℝ) : ℝ := Real.sqrt (1+k^2)

theorem vec_inner (a b c d : ℝ) : inner ℝ (vec a b) (vec c d)=a*c+b*d := by
  simp only [vec,PiLp.inner_apply,RCLike.inner_apply,Fin.sum_univ_two]
  simp
  ring

theorem radial_norm (θ : ℝ) : ‖radial θ‖=1 := by
  have h : ‖radial θ‖^2=1 := by
    rw [← real_inner_self_eq_norm_sq]
    change inner ℝ (vec _ _) (vec _ _)=1
    rw [vec_inner]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  nlinarith [norm_nonneg (radial θ)]

theorem normalLength_pos (k : ℝ) : 0 < normalLength k :=
  Real.sqrt_pos.mpr (by positivity)

theorem normal_trig (k θ : ℝ) :
    normalLength k*Real.cos (angle k θ)=Real.cos θ-k*Real.sin θ ∧
    normalLength k*Real.sin (angle k θ)=Real.sin θ+k*Real.cos θ := by
  have h : normalLength k ≠ 0 := (normalLength_pos k).ne'
  simp only [angle,Real.cos_add,Real.sin_add,Real.cos_arctan,Real.sin_arctan]
  change normalLength k*(Real.cos θ*(1/normalLength k)-Real.sin θ*(k/normalLength k))=_ ∧
    normalLength k*(Real.sin θ*(1/normalLength k)+Real.cos θ*(k/normalLength k))=_
  constructor <;> field_simp <;> ring

theorem normal_radial_inner (k θ s : ℝ) :
    inner ℝ (normal k θ) (radial s)=normalLength k*Real.cos (angle k θ-s) := by
  change inner ℝ (vec _ _) (vec _ _)=_
  rw [vec_inner,Real.cos_sub]
  have hc := (normal_trig k θ).1
  have hs := (normal_trig k θ).2
  linear_combination -Real.cos s*hc-Real.sin s*hs

theorem normal_self_radial (k θ : ℝ) : inner ℝ (normal k θ) (radial θ)=1 := by
  change inner ℝ (vec _ _) (vec _ _)=1
  rw [vec_inner]
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem derivative_factor (k l θ s : ℝ) :
    Real.sin (angle k θ-s)-l*Real.cos (angle k θ-s)=
      normalLength l*Real.sin (angle k θ-angle l s) := by
  have hc := (normal_trig l s).1
  have hs := (normal_trig l s).2
  rw [Real.sin_sub,Real.cos_sub,Real.sin_sub]
  linear_combination -Real.sin (angle k θ)*hc+Real.cos (angle k θ)*hs

/-- Analytic conditions used to prove the supporting-normal inequality.
Concrete constant and tapered profiles are constructed separately. -/
structure Profile (Θ : ℝ) where
  k : ℝ → ℝ
  r : ℝ → ℝ
  theta_nonnegative : 0 ≤ Θ
  radius_positive : ∀ t ∈ Icc 0 Θ, 0 < r t
  curvature_positive : ∀ t ∈ Icc 0 Θ, 0 < k t
  radius_derivative : ∀ t ∈ Icc 0 Θ, HasDerivAt r (-k t*r t) t
  angle_monotone : MonotoneOn (fun t => angle (k t) t) (Icc 0 Θ)
  angle_range : ∀ t ∈ Icc 0 Θ, angle (k t) t ∈ Icc 0 Real.pi

def Profile.point {Θ : ℝ} (P : Profile Θ) (t : ℝ) : Plane := P.r t • radial t
def Profile.normal {Θ : ℝ} (P : Profile Θ) (t : ℝ) : Plane := Arc.normal (P.k t) t

theorem Profile.support_derivative {Θ : ℝ} (P : Profile Θ) (θ s : ℝ) (hs : s ∈ Icc 0 Θ) :
    HasDerivAt (fun t => inner ℝ (P.normal θ) (P.point t))
      (P.r s*normalLength (P.k θ)*normalLength (P.k s)*
        Real.sin (angle (P.k θ) θ-angle (P.k s) s)) s := by
  have he : (fun t => inner ℝ (P.normal θ) (P.point t))=
      (fun t => P.r t*normalLength (P.k θ)*Real.cos (angle (P.k θ) θ-t)) := by
    funext t
    rw [Profile.normal,Profile.point,real_inner_smul_right,normal_radial_inner]
    ring
  rw [he]
  have hc := (((hasDerivAt_id s).const_sub (angle (P.k θ) θ)).cos)
  have hh := ((P.radius_derivative s hs).mul_const (normalLength (P.k θ))).mul hc
  convert! hh using 1
  dsimp
  have hd := derivative_factor (P.k θ) (P.k s) θ s
  linear_combination -(P.r s*normalLength (P.k θ))*hd

theorem Profile.support {Θ : ℝ} (P : Profile Θ) (θ s : ℝ)
    (hθ : θ ∈ Icc 0 Θ) (hs : s ∈ Icc 0 Θ) :
    inner ℝ (P.normal θ) (P.point s-P.point θ) ≤ 0 := by
  let F := fun t => inner ℝ (P.normal θ) (P.point t)
  have hd (t : ℝ) (ht : t ∈ Icc 0 Θ) := P.support_derivative θ t ht
  have hc : ContinuousOn F (Icc 0 Θ) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hsign (t : ℝ) (ht : t ∈ Icc 0 Θ) :
      (t ≤ θ → 0 ≤ deriv F t) ∧ (θ ≤ t → deriv F t ≤ 0) := by
    rw [(hd t ht).deriv]
    have hpos : 0 ≤ P.r t*normalLength (P.k θ)*normalLength (P.k t) :=
      le_of_lt (mul_pos (mul_pos (P.radius_positive t ht) (normalLength_pos _)) (normalLength_pos _))
    have hat := P.angle_range t ht
    have haθ := P.angle_range θ hθ
    constructor
    · intro hle
      apply mul_nonneg hpos
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · exact sub_nonneg.mpr (P.angle_monotone ht hθ hle)
      · linarith [hat.1,haθ.2]
    · intro hle
      apply mul_nonpos_of_nonneg_of_nonpos hpos
      apply Real.sin_nonpos_of_nonpos_of_neg_pi_le
      · exact sub_nonpos.mpr (P.angle_monotone hθ ht hle)
      · linarith [haθ.1,hat.2]
  have hle : F s ≤ F θ := by
    by_cases hsθ : s ≤ θ
    · have hsub : Icc (0 : ℝ) θ ⊆ Icc 0 Θ := Icc_subset_Icc le_rfl hθ.2
      have hm := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) θ) (hc.mono hsub)
        (fun t ht => (hd t (hsub (interior_subset ht))).differentiableAt.differentiableWithinAt)
        (fun t ht => (hsign t (hsub (interior_subset ht))).1 (interior_subset ht).2)
      exact hm ⟨hs.1,hsθ⟩ ⟨hθ.1,le_rfl⟩ hsθ
    · have hθs : θ ≤ s := le_of_not_ge hsθ
      have hsub : Icc θ Θ ⊆ Icc 0 Θ := Icc_subset_Icc hθ.1 le_rfl
      have hm := antitoneOn_of_deriv_nonpos (convex_Icc θ Θ) (hc.mono hsub)
        (fun t ht => (hd t (hsub (interior_subset ht))).differentiableAt.differentiableWithinAt)
        (fun t ht => (hsign t (hsub (interior_subset ht))).2 (interior_subset ht).1)
      exact hm ⟨le_rfl,hθ.2⟩ ⟨hθs,hs.2⟩ hθs
  rw [inner_sub_right]
  exact sub_nonpos.mpr hle

theorem Profile.radius_antitone {Θ : ℝ} (P : Profile Θ) : AntitoneOn P.r (Icc 0 Θ) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) Θ)
    (fun t ht => (P.radius_derivative t ht).continuousAt.continuousWithinAt)
    (fun t ht => (P.radius_derivative t (interior_subset ht)).differentiableAt.differentiableWithinAt)
  intro t ht
  rw [(P.radius_derivative t (interior_subset ht)).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (P.curvature_positive t (interior_subset ht)).le)
    (P.radius_positive t (interior_subset ht)).le

theorem Profile.point_norm {Θ : ℝ} (P : Profile Θ) (t : ℝ) (ht : t ∈ Icc 0 Θ) :
    ‖P.point t‖=P.r t := by
  rw [Profile.point,norm_smul,Real.norm_eq_abs,abs_of_pos (P.radius_positive t ht),radial_norm,mul_one]

end
end SilverAudit.Arc
