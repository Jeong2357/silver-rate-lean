-- SPDX-License-Identifier: GPL-3.0-only
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

namespace SilverAudit.AnalyticMatrix
open Matrix
open scoped BigOperators
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem determinant {A : E → Matrix n n ℝ} {p : E}
    (hA : ∀ i j, AnalyticAt ℝ (fun t => A t i j) p) :
    AnalyticAt ℝ (fun t => (A t).det) p := by
  simp only [Matrix.det_apply']
  fun_prop

theorem adjugate {A : E → Matrix n n ℝ} {p : E}
    (hA : ∀ i j, AnalyticAt ℝ (fun t => A t i j) p) (i j : n) :
    AnalyticAt ℝ (fun t => (A t).adjugate i j) p := by
  simp only [Matrix.adjugate_apply]
  apply determinant
  intro k l
  simp only [Matrix.updateRow_apply]
  split_ifs <;> fun_prop

theorem inverse {A : E → Matrix n n ℝ} {p : E}
    (hA : ∀ i j, AnalyticAt ℝ (fun t => A t i j) p)
    (hdet : (A p).det ≠ 0) (i j : n) :
    AnalyticAt ℝ (fun t => (A t)⁻¹ i j) p := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact ((determinant hA).inv hdet).mul (adjugate hA i j)

theorem eventually_det_ne_zero {A : E → Matrix n n ℝ} {p : E}
    (hA : ∀ i j, AnalyticAt ℝ (fun t => A t i j) p)
    (hdet : (A p).det ≠ 0) : ∀ᶠ t in nhds p, (A t).det ≠ 0 :=
  (determinant hA).continuousAt.eventually_ne hdet

end
end SilverAudit.AnalyticMatrix
