-- SPDX-License-Identifier: GPL-3.0-only
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

namespace SilverAudit.ConvexProjection
open Set
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def project (K : Set E) (hne : K.Nonempty) (hc : IsClosed K) (hv : Convex ℝ K) (x : E) : E :=
  (exists_norm_eq_iInf_of_complete_convex hne hc.isComplete hv x).choose

theorem project_mem (K : Set E) (hne : K.Nonempty) (hc : IsClosed K) (hv : Convex ℝ K) (x : E) :
    project K hne hc hv x ∈ K :=
  (exists_norm_eq_iInf_of_complete_convex hne hc.isComplete hv x).choose_spec.1

theorem project_normal (K : Set E) (hne : K.Nonempty) (hc : IsClosed K) (hv : Convex ℝ K) (x : E) :
    ∀ w ∈ K, inner ℝ (x-project K hne hc hv x) (w-project K hne hc hv x) ≤ 0 := by
  apply (norm_eq_iInf_iff_real_inner_le_zero hv (project_mem K hne hc hv x)).mp
  exact (exists_norm_eq_iInf_of_complete_convex hne hc.isComplete hv x).choose_spec.2

theorem normal_unique (K : Set E) (x v w : E) (hv : v ∈ K) (hw : w ∈ K)
    (hnv : ∀ q ∈ K, inner ℝ (x-v) (q-v) ≤ 0)
    (hnw : ∀ q ∈ K, inner ℝ (x-w) (q-w) ≤ 0) : v=w := by
  have h1 := hnv w hw
  have h2 := hnw v hv
  have he : inner ℝ (x-v) (w-v) + inner ℝ (x-w) (v-w) = ‖v-w‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right]
    ring
  have hn : ‖v-w‖ = 0 := by nlinarith [sq_nonneg ‖v-w‖, norm_nonneg (v-w)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

theorem project_iff (K : Set E) (hne : K.Nonempty) (hc : IsClosed K) (hv : Convex ℝ K) (x v : E) :
    project K hne hc hv x = v ↔ v ∈ K ∧ ∀ w ∈ K, inner ℝ (x-v) (w-v) ≤ 0 := by
  constructor
  · intro he
    exact he ▸ ⟨project_mem K hne hc hv x,project_normal K hne hc hv x⟩
  · intro h
    exact normal_unique K x _ v (project_mem K hne hc hv x) h.1 (project_normal K hne hc hv x) h.2

theorem project_lipschitz (K : Set E) (hne : K.Nonempty) (hc : IsClosed K) (hv : Convex ℝ K) (x y : E) :
    ‖project K hne hc hv x-project K hne hc hv y‖ ≤ ‖x-y‖ := by
  let v := project K hne hc hv x
  let w := project K hne hc hv y
  have h1 := project_normal K hne hc hv x w (project_mem K hne hc hv y)
  have h2 := project_normal K hne hc hv y v (project_mem K hne hc hv x)
  have hi : ‖v-w‖^2 ≤ inner ℝ (x-y) (v-w) := by
    have he : inner ℝ (x-v) (w-v) + inner ℝ (y-w) (v-w) =
        ‖v-w‖^2-inner ℝ (x-y) (v-w) := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right]
      ring
    change inner ℝ (x-v) (w-v) ≤ 0 at h1
    change inner ℝ (y-w) (v-w) ≤ 0 at h2
    linarith
  have hb := real_inner_le_norm (x-y) (v-w)
  change ‖v-w‖ ≤ ‖x-y‖
  nlinarith [norm_nonneg (v-w),norm_nonneg (x-y)]

theorem project_minimum (K : Set E) (hne : K.Nonempty) (hc : IsClosed K) (hv : Convex ℝ K) (x : E) :
    ∃! v : E, v ∈ K ∧ ∀ w ∈ K, ‖x-v‖^2 ≤ ‖x-w‖^2 := by
  letI : Nonempty K := hne.to_subtype
  let v := project K hne hc hv x
  have hmin (w : E) (hw : w ∈ K) : ‖x-v‖^2 ≤ ‖x-w‖^2 := by
    have hn := project_normal K hne hc hv x w hw
    have he : x-w = (x-v)-(w-v) := by abel
    rw [he,norm_sub_sq_real (x-v) (w-v)]
    change inner ℝ (x-v) (w-v) ≤ 0 at hn
    nlinarith [sq_nonneg ‖w-v‖]
  refine ⟨v,⟨project_mem K hne hc hv x,hmin⟩,fun w hw => ?_⟩
  have hn : ∀ q ∈ K, inner ℝ (x-w) (q-w) ≤ 0 := by
    apply (norm_eq_iInf_iff_real_inner_le_zero hv hw.1).mp
    apply le_antisymm
    · apply le_ciInf
      intro q
      have hh := hw.2 q q.2
      nlinarith [norm_nonneg (x-w),norm_nonneg (x-q)]
    · exact ciInf_le_of_le ⟨0,by rintro _ ⟨q,rfl⟩; exact norm_nonneg _⟩ ⟨w,hw.1⟩ le_rfl
  exact normal_unique K x w v hw.1 (project_mem K hne hc hv x) hn (project_normal K hne hc hv x)

end
end SilverAudit.ConvexProjection
