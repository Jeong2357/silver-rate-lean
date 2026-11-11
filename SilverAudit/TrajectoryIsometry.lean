-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TrajectoryPlanes
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

namespace SilverAudit.Trajectory
open Set
noncomputable section
set_option maxHeartbeats 800000
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def Data.isometry {n : ℕ} (D : Data E n) (U : E →ₗᵢ[ℝ] F) : Data F n where
  x t := U (D.x t)
  z t := U (D.z t)
  g t := U (D.g t)
  d := D.d
  steps := D.steps
  split t := by rw [D.split,map_add]
  update t := by rw [D.update,map_sub,map_smul]
  nonnegative := D.nonnegative
  origin t := by rw [U.inner_map_map]; exact D.origin t
  supports t s := by rw [← map_sub,U.inner_map_map]; exact D.supports t s

variable [CompleteSpace E]
/-- An actual orthogonal transformation taking one unit vector to any other. -/
theorem exists_unit_alignment (e v : E) (he : ‖e‖=1) (hv : ‖v‖=1) :
    ∃ U : E ≃ₗᵢ[ℝ] E, U e=v := by
  refine ⟨(ℝ ∙ (e-v))ᗮ.reflection,?_⟩
  exact Submodule.reflection_sub (he.trans hv.symm)

/-- The final orthogonal change and common spatial scaling, including the
positive-part height inequality. The transformed finite data are still actual
compatible subgradient data and thus have an actual finite-plane potential. -/
theorem align_source_interface {n : ℕ} (D : Data E n) (he : ‖D.x 0‖=1)
    (δ c Z : ℝ)
    (hb : ∀ t, 0 ≤ inner ℝ (D.x 0) (D.z t) ∧
      δ⁻¹*max (inner ℝ (D.x 0) (D.z t)-Z) 0 ≤ D.d t ∧
      0 ≤ inner ℝ (D.x 0) (D.g t) ∧ inner ℝ (D.x 0) (D.g t) ≤ c/δ)
    (Y : E) (hY : Y ≠ 0) :
    ∃ T : Data E n, T.steps=D.steps ∧ T.x 0=Y ∧
      (∀ t, T.d t=‖Y‖^2*D.d t) ∧
      ∀ t, 0 ≤ inner ℝ Y (T.z t) ∧
        δ⁻¹*max (inner ℝ Y (T.z t)-‖Y‖^2*Z) 0 ≤ T.d t ∧
        0 ≤ inner ℝ Y (T.g t) ∧ inner ℝ Y (T.g t) ≤ (c/δ)*‖Y‖^2 := by
  have ha : 0 < ‖Y‖ := norm_pos_iff.mpr hY
  have hv : ‖‖Y‖⁻¹ • Y‖=1 := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),inv_mul_cancel₀ ha.ne']
  obtain ⟨U,hU⟩ := exists_unit_alignment (D.x 0) (‖Y‖⁻¹ • Y) he hv
  let T := (D.isometry U.toLinearIsometry).scale n ‖Y‖
  have hstart : T.x 0=Y := by
    change ‖Y‖ • U (D.x 0)=Y
    rw [hU,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  have hz (t : Fin (n+1)) : inner ℝ Y (T.z t)=‖Y‖^2*inner ℝ (D.x 0) (D.z t) := by
    rw [← hstart]
    change inner ℝ (‖Y‖ • U (D.x 0)) (‖Y‖ • U (D.z t))=_
    rw [Moreau.inner_scale,U.inner_map_map,hstart]
  have hg (t : Fin (n+1)) : inner ℝ Y (T.g t)=‖Y‖^2*inner ℝ (D.x 0) (D.g t) := by
    rw [← hstart]
    change inner ℝ (‖Y‖ • U (D.x 0)) (‖Y‖ • U (D.g t))=_
    rw [Moreau.inner_scale,U.inner_map_map,hstart]
  refine ⟨T,rfl,hstart,fun _ => rfl,fun t => ?_⟩
  rw [hz,hg]
  refine ⟨mul_nonneg (sq_nonneg _) (hb t).1,?_,mul_nonneg (sq_nonneg _) (hb t).2.2.1,?_⟩
  · have hmax : max (‖Y‖^2*inner ℝ (D.x 0) (D.z t)-‖Y‖^2*Z) 0=
        ‖Y‖^2*max (inner ℝ (D.x 0) (D.z t)-Z) 0 := by
      rw [← mul_sub,mul_max_of_nonneg _ _ (sq_nonneg _),mul_zero]
    rw [hmax]
    change δ⁻¹*(‖Y‖^2*max (inner ℝ (D.x 0) (D.z t)-Z) 0) ≤ ‖Y‖^2*D.d t
    nlinarith [mul_le_mul_of_nonneg_left (hb t).2.1 (sq_nonneg ‖Y‖)]
  · nlinarith [mul_le_mul_of_nonneg_left (hb t).2.2.2 (sq_nonneg ‖Y‖)]

end
end SilverAudit.Trajectory
