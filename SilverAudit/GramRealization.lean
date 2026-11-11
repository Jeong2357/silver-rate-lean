-- SPDX-License-Identifier: GPL-3.0-only
import Mathlib.Analysis.Matrix.PosDef

namespace SilverAudit.GramRealization
open Matrix
open scoped BigOperators
noncomputable section

def GramSpace (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (_hA : A.PosDef) := Fin n → ℝ

instance gramNorm (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
    NormedAddCommGroup (GramSpace n A hA) := A.toNormedAddCommGroup hA

instance gramInner (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
    InnerProductSpace ℝ (GramSpace n A hA) := A.toInnerProductSpace hA.posSemidef

instance gramFinite (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
    FiniteDimensional ℝ (GramSpace n A hA) := inferInstanceAs (FiniteDimensional ℝ (Fin n → ℝ))

/-- Realization of a positive definite Gram matrix by a linear map to Euclidean
space. The matrix entries remain the actual inner products of all vectors. -/
theorem exists_realization (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
    ∃ T : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n), ∀ u v,
      inner ℝ (T u) (T v) = ∑ i, ∑ j, u i * A i j * v j := by
  have hdim : Module.finrank ℝ (GramSpace n A hA) = n := by
    change Module.finrank ℝ (Fin n → ℝ) = n
    simp
  let B := (stdOrthonormalBasis ℝ (GramSpace n A hA)).reindex (finCongr hdim)
  let T : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun u => B.repr u
      map_add' := fun u v => B.repr.map_add u v
      map_smul' := fun a u => B.repr.map_smul a u }
  refine ⟨T,fun u v => ?_⟩
  change inner ℝ (B.repr u) (B.repr v) = _
  refine (B.repr.inner_map_map (show GramSpace n A hA from u)
    (show GramSpace n A hA from v)).trans ?_
  change (A *ᵥ v) ⬝ᵥ star u = _
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def realize (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
    (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := (exists_realization n A hA).choose

theorem realize_inner (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (u v : Fin n → ℝ) :
    inner ℝ (realize n A hA u) (realize n A hA v) = ∑ i, ∑ j, u i*A i j*v j :=
  (exists_realization n A hA).choose_spec u v

theorem realize_injective (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
    Function.Injective (realize n A hA) := by
  intro u v huv
  have hz : realize n A hA (u-v) = 0 := by rw [map_sub,huv,sub_self]
  by_contra hne
  have hpos := hA.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  have he := realize_inner n A hA (u-v) (u-v)
  rw [hz,inner_zero_left] at he
  have hp : 0 < ∑ i, ∑ j, (u-v) i * A i j * (u-v) j := by
    simpa only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum, mul_assoc] using hpos
  linarith

end
end SilverAudit.GramRealization
