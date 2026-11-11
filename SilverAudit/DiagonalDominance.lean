-- SPDX-License-Identifier: GPL-3.0-only
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Gershgorin

namespace SilverAudit

/-- Positive diagonal dominance of a real symmetric matrix implies positive definiteness. -/
theorem posDef_of_diagonal_dominance {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hsym : A.IsHermitian)
    (hdom : ∀ i, ∑ j ∈ Finset.univ.erase i, |A i j| < A i i) : A.PosDef := by
  rw [hsym.posDef_iff_eigenvalues_pos]
  intro k
  have hx : (fun i => hsym.eigenvectorBasis k i) ≠ (0 : n → ℝ) := by
    intro h
    apply hsym.eigenvectorBasis.toBasis.ne_zero k
    ext i
    exact congrFun h i
  have heig : Module.End.HasEigenvalue (Matrix.toLin' A) (hsym.eigenvalues k) := by
    apply Module.End.hasEigenvalue_of_hasEigenvector
    apply Module.End.hasEigenvector_iff.mpr
    refine ⟨?_, hx⟩
    apply Module.End.mem_eigenspace_iff.mpr
    exact hsym.mulVec_eigenvectorBasis k
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball heig
  simp only [Metric.mem_closedBall, Real.dist_eq, Real.norm_eq_abs] at hi
  have hd := hdom i
  have hab := (abs_le.mp hi).1
  linarith

end SilverAudit
