-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.MoreauBlockGlue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Convex.Function

namespace SilverAudit.AffinePotentials
open Set
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def scaled (a : ℝ) (L : E →L[ℝ] F) (B : F) (ψ : F → ℝ) (x : E) : ℝ :=
  a^2*ψ (a⁻¹ • (L x-B))

theorem scaled_continuous (a : ℝ) (L : E →L[ℝ] F) (B : F) (ψ : F → ℝ) (hc : Continuous ψ) :
    Continuous (scaled a L B ψ) := by unfold scaled; fun_prop

theorem scaled_convex (a : ℝ) (L : E →L[ℝ] F) (B : F) (ψ : F → ℝ)
    (hv : ConvexOn ℝ univ ψ) : ConvexOn ℝ univ (scaled a L B ψ) := by
  refine ⟨convex_univ,fun x hx y hy s t hs ht hst => ?_⟩
  have he : a⁻¹ • (L (s • x+t • y)-B)=s • (a⁻¹ • (L x-B))+t • (a⁻¹ • (L y-B)) := by
    calc
      _ = a⁻¹ • (s • L x+t • L y-(s+t) • B) := by rw [map_add,map_smul,map_smul,hst,one_smul]
      _ = _ := by module
  have h := hv.2 (mem_univ (a⁻¹ • (L x-B))) (mem_univ (a⁻¹ • (L y-B))) hs ht hst
  change a^2*ψ (a⁻¹ • (L (s • x+t • y)-B)) ≤ s*(a^2*ψ (a⁻¹ • (L x-B)))+t*(a^2*ψ (a⁻¹ • (L y-B)))
  rw [he]
  calc
    _ ≤ a^2*(s*ψ (a⁻¹ • (L x-B))+t*ψ (a⁻¹ • (L y-B))) := mul_le_mul_of_nonneg_left h (sq_nonneg a)
    _ = _ := by ring

theorem scaled_nonnegative (a : ℝ) (L : E →L[ℝ] F) (B : F) (ψ : F → ℝ)
    (hn : ∀ x, 0 ≤ ψ x) (x : E) : 0 ≤ scaled a L B ψ x := mul_nonneg (sq_nonneg a) (hn _)

theorem scaled_zero (a : ℝ) (L : E →L[ℝ] F) (B : F) (ψ : F → ℝ)
    (hz : ψ (a⁻¹ • (-B))=0) : scaled a L B ψ 0=0 := by simp only [scaled,map_zero,zero_sub,hz,mul_zero]

variable [CompleteSpace E] [CompleteSpace F]

/-- The supporting inequality for an actual shifted, scaled block function;
the new gradient is the adjoint pullback of the original supporting vector. -/
theorem scaled_support (a : ℝ) (ha : a ≠ 0) (L : E →L[ℝ] F) (B : F) (ψ : F → ℝ)
    (z g : F) (d : ℝ) (hvalue : ψ z=d) (hsupport : ∀ w, d+inner ℝ g (w-z) ≤ ψ w)
    (x : E) (hL : L x-B=a • z) :
    scaled a L B ψ x=a^2*d ∧
    ∀ w : E, a^2*d+inner ℝ (a • L.adjoint g) (w-x) ≤ scaled a L B ψ w := by
  have hnorm : a⁻¹ • (L x-B)=z := by rw [hL,smul_smul,inv_mul_cancel₀ ha,one_smul]
  refine ⟨by rw [scaled,hnorm,hvalue],fun w => ?_⟩
  have h := mul_le_mul_of_nonneg_left (hsupport (a⁻¹ • (L w-B))) (sq_nonneg a)
  have hdiff : a⁻¹ • (L w-B)-z=a⁻¹ • L (w-x) := by
    rw [← hnorm,map_sub]
    module
  have he : a^2*inner ℝ g (a⁻¹ • (L w-B)-z)=inner ℝ (a • L.adjoint g) (w-x) := by
    rw [hdiff,real_inner_smul_right,real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left]
    field_simp <;> ring
  rw [mul_add,he] at h
  exact h

end
end SilverAudit.AffinePotentials
