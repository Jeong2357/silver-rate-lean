-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ArcBarrierStrict
import SilverAudit.CompactConstraints

namespace SilverAudit.Arc
open Set
noncomputable section
set_option maxHeartbeats 800000

abbrev ConstraintIndex (Θ : ℝ) := Fin 2 ⊕ Icc (0 : ℝ) Θ
def barrierNormal (Θ : ℝ) : ConstraintIndex Θ → Plane :=
  Sum.elim (fun i => ![vec (-1) 0,vec 0 (-1)] i) (fun t => perpendicular t.val)
def barrierOffset {Θ : ℝ} (P : Profile Θ) : ConstraintIndex Θ → ℝ :=
  Sum.elim (fun _ => 0) (fun t => P.barrier t.val)

theorem continuous_barrierNormal (Θ : ℝ) : Continuous (barrierNormal Θ) := by
  apply continuous_sum_dom.mpr
  exact ⟨continuous_of_discreteTopology,continuous_perpendicular.comp continuous_subtype_val⟩

theorem continuous_barrierOffset {Θ : ℝ} (P : Profile Θ)
    (hk : Continuous P.k) (hr : Continuous P.r) (hkp : ∀ t, 0 < P.k t) : Continuous (barrierOffset P) := by
  apply continuous_sum_dom.mpr
  refine ⟨continuous_const,?_⟩
  have hc : Continuous P.barrier := continuous_iff_continuousAt.mpr
    (fun t => (domainIntegral_derivative P.k P.r hk hr hkp Θ t).continuousAt)
  exact hc.comp continuous_subtype_val

theorem barrier_constraints {Θ : ℝ} (P : Profile Θ) (R : Plane) :
    (∀ i : ConstraintIndex Θ, inner ℝ (barrierNormal Θ i) R ≤ barrierOffset P i) ↔ R ∈ P.domain := by
  constructor
  · intro h
    have h0 := h (.inl 0)
    have h1 := h (.inl 1)
    simp only [barrierNormal,barrierOffset,Sum.elim_inl,Matrix.cons_val_zero,Matrix.cons_val_one,inner_vec_left] at h0 h1
    refine ⟨by linarith,by linarith,fun t ht => ?_⟩
    exact h (.inr ⟨t,ht⟩)
  · intro h i
    cases i with
    | inl j =>
      fin_cases j
      · change inner ℝ (vec (-1) 0) R ≤ 0
        rw [inner_vec_left]
        linarith [h.1]
      · change inner ℝ (vec 0 (-1)) R ≤ 0
        rw [inner_vec_left]
        linarith [h.2.1]
    | inr t => exact h.2.2 t.val t.property

theorem domain_normal_orthogonal (ε : ℝ) (hε : 0 < ε) (P : Profile (terminalAngle ε))
    (hk : Continuous P.k) (hr : Continuous P.r) (hkp : ∀ t, 0 < P.k t)
    (R : Plane) (hR : R ∈ P.domain) (Z : Plane)
    (hZ : ∀ w ∈ P.domain, inner ℝ Z (w-R) ≤ 0) : inner ℝ Z (arcProject ε hε P R)=0 := by
  obtain ⟨S,hS0,hS1,hS⟩ := P.domain_strict_point hε hk hr hkp
  apply CompactConstraints.normal_orthogonal (barrierNormal (terminalAngle ε)) (barrierOffset P)
    (continuous_barrierNormal _) (continuous_barrierOffset P hk hr hkp) R S (arcProject ε hε P R) Z
    ((barrier_constraints P R).mpr hR)
  · intro i
    cases i with
    | inl j =>
      fin_cases j
      · change inner ℝ (vec (-1) 0) S < 0
        rw [inner_vec_left]
        linarith
      · change inner ℝ (vec 0 (-1)) S < 0
        rw [inner_vec_left]
        linarith
    | inr t => exact hS t.val t.property
  · intro i hi
    cases i with
    | inl j =>
      fin_cases j
      · have hR0 : R 0=0 := by
          change inner ℝ (vec (-1) 0) R=0 at hi
          rw [inner_vec_left] at hi
          linarith
        have hc := domain_subset_cone ε hε P hR
        have hR1 : R 1=0 := by nlinarith [hc.1,hc.2]
        have he : R=0 := by
          apply WithLp.ofLp_injective 2
          ext j
          fin_cases j <;> assumption
        rw [he,arcProject_of_mem ε hε P 0 P.zero_mem_hull,inner_zero_right]
      · have hR1 : R 1=0 := by
          change inner ℝ (vec 0 (-1)) R=0 at hi
          rw [inner_vec_left] at hi
          linarith
        have hp := arcProject_bottom ε hε P R hR.1 hR1
        change inner ℝ (vec 0 (-1)) (arcProject ε hε P R)=0
        rw [inner_vec_left,hp]
        ring
    | inr t => exact active_barrier_projection ε hε P hk hr hkp R hR t.val t.property hi
  · intro w hw
    exact hZ w ((barrier_constraints P w).mp hw)

theorem domain_signed_inverse (ε : ℝ) (hε : 0 < ε) (P : Profile (terminalAngle ε))
    (hk : Continuous P.k) (hr : Continuous P.r) (hkp : ∀ t, 0 < P.k t)
    (R : Plane) (hR : R ∈ P.domain) (α : ℝ) :
    ∃ R' ∈ P.domain, R'=R+α • arcProject ε hε P R' := by
  exact ProjectionPotential.signed_inverse P.hull (hull_closed ε hε P) (convex_convexHull ℝ _)
    P.zero_mem_hull (P.r 0) (hull_norm_bound ε hε P)
    P.domain P.domain_closed P.domain_convex P.domain_zero
    (domain_normal_orthogonal ε hε P hk hr hkp) R hR α

end
end SilverAudit.Arc
