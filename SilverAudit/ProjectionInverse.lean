-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ProjectionPotential

namespace SilverAudit.ProjectionPotential
open Set
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

def energy (K : Set E) (hc : IsClosed K) (hv : Convex ℝ K) (hz : (0 : E) ∈ K)
    (R : E) (α : ℝ) (x : E) : ℝ := (1/2)*‖x-R‖^2-α*potential K hc hv hz x

theorem energy_hasGradientAt (K : Set E) (hc : IsClosed K) (hv : Convex ℝ K) (hz : (0 : E) ∈ K)
    (R : E) (α : ℝ) (x : E) : HasGradientAt (energy K hc hv hz R α)
      (x-R-α • ConvexProjection.project K ⟨0,hz⟩ hc hv x) x := by
  have hq := (Problem.quadratic_hasGradientAt (E := E) 1 (x-R)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const R)
  simp only [one_smul,ContinuousLinearMap.comp_id] at hq
  have hp := (potential_hasGradientAt K hc hv hz x).hasFDerivAt.const_mul α
  have h := hq.sub hp
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert! h using 1
  ext y
  simp only [InnerProductSpace.toDual_apply_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,inner_sub_left,real_inner_smul_left,smul_eq_mul]

theorem energy_coercive_bound (K : Set E) (hc : IsClosed K) (hv : Convex ℝ K) (hz : (0 : E) ∈ K)
    (c : ℝ) (hb : ∀ w ∈ K, ‖w‖ ≤ c) (R : E) (α : ℝ) (x : E) :
    energy K hc hv hz R α 0+‖x‖^2/2-(‖R‖+|α| *c)*‖x‖ ≤ energy K hc hv hz R α x := by
  have hn := potential_nonnegative K hc hv hz x
  have hp := potential_bound K hc hv hz c hb x
  have h1 := mul_le_mul_of_nonneg_right (le_abs_self α) hn
  have h2 := mul_le_mul_of_nonneg_left hp (abs_nonneg α)
  have hi := real_inner_le_norm x R
  dsimp [energy]
  rw [potential_zero, mul_zero,sub_zero,zero_sub,norm_neg,norm_sub_sq_real]
  nlinarith

theorem energy_minimum (K : Set E) (hc : IsClosed K) (hv : Convex ℝ K) (hz : (0 : E) ∈ K)
    (c : ℝ) (hb : ∀ w ∈ K, ‖w‖ ≤ c)
    (D : Set E) (hD : IsClosed D) (hD0 : (0 : E) ∈ D) (R : E) (α : ℝ) :
    ∃ x ∈ D, ∀ y ∈ D, energy K hc hv hz R α x ≤ energy K hc hv hz R α y := by
  have hc0 : 0 ≤ c := by simpa using hb 0 hz
  let M := ‖R‖+|α| *c
  have hM : 0 ≤ M := add_nonneg (norm_nonneg R) (mul_nonneg (abs_nonneg α) hc0)
  let r := 2*M+1
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hcompact : IsCompact (D ∩ Metric.closedBall 0 r) := (isCompact_closedBall _ _).inter_left hD
  have hzero : (0 : E) ∈ D ∩ Metric.closedBall 0 r := ⟨hD0,by simpa using hr⟩
  have hcont : Continuous (energy K hc hv hz R α) := continuous_iff_continuousAt.mpr
    (fun x => (energy_hasGradientAt K hc hv hz R α x).continuousAt)
  obtain ⟨x,hx,hmin⟩ := hcompact.exists_isMinOn ⟨0,hzero⟩ hcont.continuousOn
  refine ⟨x,hx.1,fun y hy => ?_⟩
  by_cases hyr : ‖y‖ ≤ r
  · exact hmin ⟨hy,by simpa using hyr⟩
  · have hbound := energy_coercive_bound K hc hv hz c hb R α y
    have hlarge : 2*M+1 < ‖y‖ := lt_of_not_ge hyr
    have he : energy K hc hv hz R α 0 ≤ energy K hc hv hz R α y := by
      change energy K hc hv hz R α 0+‖y‖^2/2-M*‖y‖ ≤ _ at hbound
      nlinarith [norm_nonneg y]
    exact (hmin hzero).trans he

/-- A variational proof of the signed inverse step. It uses actual projections
and compact minimization, so no fixed-point oracle is required. -/
theorem signed_inverse (K : Set E) (hc : IsClosed K) (hv : Convex ℝ K) (hz : (0 : E) ∈ K)
    (c : ℝ) (hb : ∀ w ∈ K, ‖w‖ ≤ c)
    (D : Set E) (hDc : IsClosed D) (hDv : Convex ℝ D) (hD0 : (0 : E) ∈ D)
    (htangent : ∀ x ∈ D, ∀ Z : E, (∀ w ∈ D, inner ℝ Z (w-x) ≤ 0) →
      inner ℝ Z (ConvexProjection.project K ⟨0,hz⟩ hc hv x)=0)
    (R : E) (hR : R ∈ D) (α : ℝ) :
    ∃ x ∈ D, x=R+α • ConvexProjection.project K ⟨0,hz⟩ hc hv x := by
  obtain ⟨x,hx,hmin⟩ := energy_minimum K hc hv hz c hb D hDc hD0 R α
  let p := ConvexProjection.project K ⟨0,hz⟩ hc hv x
  let Z := R-x+α • p
  have hm : IsMinOn (energy K hc hv hz R α) D x := hmin
  have hn (w : E) (hw : w ∈ D) : inner ℝ Z (w-x) ≤ 0 := by
    have hlocal : IsLocalMinOn (energy K hc hv hz R α) D x :=
      hm.localize
    have hh := hlocal.hasFDerivWithinAt_nonneg
      (energy_hasGradientAt K hc hv hz R α x).hasFDerivAt.hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset (hDv.segment_subset hx hw))
    change 0 ≤ inner ℝ (x-R-α • p) (w-x) at hh
    have he : Z=-(x-R-α • p) := by dsimp [Z]; abel
    rw [he,inner_neg_left]
    exact neg_nonpos.mpr hh
  have horth : inner ℝ Z p=0 := htangent x hx Z hn
  have he : ‖Z‖^2=inner ℝ Z (R-x)+α*inner ℝ Z p := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rhs; change R-x+α • p
    rw [inner_add_right,real_inner_smul_right]
  rw [horth,mul_zero,add_zero] at he
  have hnR := hn R hR
  have hnZ : ‖Z‖=0 := by nlinarith [norm_nonneg Z,sq_nonneg ‖Z‖]
  have hzZ : Z=0 := norm_eq_zero.mp hnZ
  refine ⟨x,hx,?_⟩
  apply (sub_eq_zero.mp ?_).symm
  calc
    R+α • p-x=Z := by dsimp [Z]; abel
    _ = 0 := hzZ

end
end SilverAudit.ProjectionPotential
