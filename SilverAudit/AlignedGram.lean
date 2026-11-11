-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GramRealization
import Mathlib.Analysis.InnerProductSpace.ProdL2

namespace SilverAudit.GramRealization
open scoped BigOperators
noncomputable section
variable {U E H : Type*} [AddCommGroup U] [Module ℝ U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Align the distinguished unit vector with a prescribed unit vector in the old
space, placing every remaining component in a fresh orthogonal factor. -/
def align (T : U →ₗ[ℝ] H) (y : U) (Y : E) : U →ₗ[ℝ] WithLp 2 (E × H) where
  toFun u := WithLp.toLp 2 (inner ℝ (T y) (T u) • Y,
    T u-inner ℝ (T y) (T u) • T y)
  map_add' u v := by
    apply (WithLp.ofLp_injective _)
    simp only [WithLp.ofLp_toLp, WithLp.ofLp_add, map_add, inner_add_right, add_smul]
    apply Prod.ext <;> dsimp <;> module
  map_smul' a u := by
    apply (WithLp.ofLp_injective _)
    simp only [WithLp.ofLp_toLp, WithLp.ofLp_smul, map_smul, inner_smul_right,
      RingHom.id_apply, smul_smul, smul_sub]
    apply Prod.ext <;> dsimp <;> module

theorem align_distinguished (T : U →ₗ[ℝ] H) (y : U) (Y : E)
    (hy : inner ℝ (T y) (T y) = 1) : align T y Y y = WithLp.toLp 2 (Y,0) := by
  change WithLp.toLp 2 (inner ℝ (T y) (T y) • Y, T y-inner ℝ (T y) (T y) • T y) = _
  rw [hy,one_smul,one_smul,sub_self]

theorem align_inner (T : U →ₗ[ℝ] H) (y : U) (Y : E)
    (hy : inner ℝ (T y) (T y)=1) (hY : inner ℝ Y Y=1) (u v : U) :
    inner ℝ (align T y Y u) (align T y Y v) = inner ℝ (T u) (T v) := by
  change inner ℝ (inner ℝ (T y) (T u) • Y) (inner ℝ (T y) (T v) • Y) +
    inner ℝ (T u-inner ℝ (T y) (T u) • T y)
      (T v-inner ℝ (T y) (T v) • T y) = _
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,hy,hY]
  rw [real_inner_comm (T y) (T u)]
  ring

def embedOld (v : E) : WithLp 2 (E × H) := WithLp.toLp 2 (v,0)

theorem embedOld_inner (v w : E) : inner ℝ (embedOld (H := H) v) (embedOld w) = inner ℝ v w := by
  simp [embedOld]

theorem align_inner_old (T : U →ₗ[ℝ] H) (y : U) (Y : E) (u : U) (v : E) :
    inner ℝ (align T y Y u) (embedOld v) = inner ℝ (T y) (T u) * inner ℝ Y v := by
  change inner ℝ (inner ℝ (T y) (T u) • Y) v + inner ℝ _ 0 = _
  simp only [inner_zero_right,add_zero,real_inner_smul_left]

theorem aligned_realization (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (y : Fin n → ℝ) (hy : (∑ i, ∑ j, y i*A i j*y j)=1)
    (Y : E) (hY : inner ℝ Y Y=1) :
    ∃ T : (Fin n → ℝ) →ₗ[ℝ] WithLp 2 (E × EuclideanSpace ℝ (Fin n)),
      T y=embedOld Y ∧
      (∀ u v, inner ℝ (T u) (T v)=∑ i, ∑ j, u i*A i j*v j) ∧
      ∀ u v, inner ℝ (T u) (embedOld v)=(∑ i, ∑ j, y i*A i j*u j)*inner ℝ Y v := by
  let T := realize n A hA
  have hTy : inner ℝ (T y) (T y)=1 := (realize_inner n A hA y y).trans hy
  refine ⟨align T y Y,align_distinguished T y Y hTy,fun u v => ?_,fun u v => ?_⟩
  · exact (align_inner T y Y hTy hY u v).trans (realize_inner n A hA u v)
  · rw [align_inner_old,realize_inner]

end
end SilverAudit.GramRealization
