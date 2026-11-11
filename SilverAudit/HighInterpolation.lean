-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighScoreDerivative
import SilverAudit.GramRealization
import SilverAudit.FiniteInterpolation
import SilverAudit.Problem

namespace SilverAudit.HighInterpolation
open HighParameters HighAffine HighNeighborhood
noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 8)

theorem endpoint_plane_dominates (θ : Param) (ξ : Coordinates)
    (hf : FiniteConditions θ ξ) (hμ : 0 ≤ θ 15) (i j : Fin 8) (e : Fin 2) :
    HighNeighborhood.inner ξ (gradient θ j) (endpoint θ i e) ≤
      HighNeighborhood.inner ξ (gradient θ i) (endpoint θ i e) := by
  have h := (hf.2.2.2.2 hμ).1 i e (comparisonIndex j)
  rw [comparison_lookup] at h
  simp only [plane,all_offsets_zero θ ξ hf.1,sub_zero] at h
  linarith

theorem endpoint_plane_nonnegative (θ : Param) (ξ : Coordinates)
    (hf : FiniteConditions θ ξ) (hμ : 0 ≤ θ 15) (i : Fin 8) (e : Fin 2) :
    0 ≤ HighNeighborhood.inner ξ (gradient θ i) (endpoint θ i e) := by
  have h := (hf.2.2.2.2 hμ).1 i e 0
  change 0 ≤ plane θ ξ i (endpoint θ i e) at h
  simpa only [plane,all_offsets_zero θ ξ hf.1,sub_zero] using h

/-- Every feasible finite system produces an actual smooth convex function in
eight-dimensional Euclidean space, interpolating all sixteen endpoint data. -/
theorem finite_endpoint_function (θ : Param) (ξ : Coordinates)
    (hf : FiniteConditions θ ξ) (hμ : 0 ≤ θ 15) :
    ∃ T : Vector →ₗ[ℝ] Space, ∃ f : Space → ℝ, ∃ grad : Space → Space,
      (∀ u v, Inner.inner ℝ (T u) (T v) = HighNeighborhood.inner ξ u v) ∧
      Function.Injective T ∧ Problem.Admissible f grad ∧ f 0=0 ∧ (∀ x, 0 ≤ f x) ∧
      T (position θ 0) ≠ 0 ∧
      (∀ i : Fin 8, grad (T (position θ i)) = θ 15 • T (gradient θ i)) ∧
      (∀ (i : Fin 8) (e : Fin 2),
        grad (T (endpoint θ i e)+θ 15 • T (gradient θ i)) = θ 15 • T (gradient θ i) ∧
        f (T (endpoint θ i e)+θ 15 • T (gradient θ i)) =
          θ 15 * HighNeighborhood.inner ξ (gradient θ i) (endpoint θ i e) +
            ‖θ 15 • T (gradient θ i)‖^2/2) := by
  let T := GramRealization.realize 8 (gramOf ξ) hf.2.1
  have hT (u v : Vector) : Inner.inner ℝ (T u) (T v) = HighNeighborhood.inner ξ u v :=
    GramRealization.realize_inner 8 (gramOf ξ) hf.2.1 u v
  let rows := List.ofFn (fun i : Fin 8 => (θ 15 • T (gradient θ i),(0 : ℝ)))
  have hc : ∀ r ∈ rows, 0 ≤ r.2 := by
    intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact le_rfl
  let P := Moreau.planeEpigraph rows hc
  have hs (i : Fin 8) (e : Fin 2) : Moreau.Supports P (T (endpoint θ i e))
      (θ 15 * HighNeighborhood.inner ξ (gradient θ i) (endpoint θ i e))
      (θ 15 • T (gradient θ i)) := by
    apply Moreau.active_plane_supports rows hc
    · exact mul_nonneg hμ (endpoint_plane_nonnegative θ ξ hf hμ i e)
    · have he : Inner.inner ℝ (θ 15 • T (gradient θ i)) (T (endpoint θ i e)) -
        θ 15 * HighNeighborhood.inner ξ (gradient θ i) (endpoint θ i e) = 0 := by
        rw [real_inner_smul_left,hT,sub_self]
      rw [he]
      exact List.mem_ofFn.mpr ⟨i,rfl⟩
    · intro r hr
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
      simp only [real_inner_smul_left,hT,sub_zero]
      exact mul_le_mul_of_nonneg_left (endpoint_plane_dominates θ ξ hf hμ i j e) hμ
  have hi (i : Fin 8) (e : Fin 2) := Moreau.envelope_interpolates P _ _ _ (hs i e)
  have hinj := GramRealization.realize_injective 8 (gramOf ξ) hf.2.1
  refine ⟨T,Moreau.envelope P,Moreau.gradient P,hT,hinj,
    ⟨Moreau.envelope_convex P,Moreau.envelope_hasGradientAt P,Moreau.gradient_lipschitz P⟩,
    Moreau.envelope_zero P,Moreau.envelope_nonnegative P,?_,?_,hi⟩
  · intro hz
    have he : T (position θ 0) = T 0 := by simpa using hz
    exact source_nonzero θ ξ hf.2.2.1 (hinj he)
  · intro i
    have he : T (endpoint θ i 0)+θ 15 • T (gradient θ i) = T (position θ i) := by
      have hz : endpoint θ i 0 = position θ i-θ 15 • gradient θ i := rfl
      rw [hz,map_sub,map_smul]
      abel
    simpa only [he] using (hi i 0).1

end
end SilverAudit.HighInterpolation
