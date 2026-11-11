-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ShallowActualRealization

namespace SilverAudit.Trajectory
open GramRealization
noncomputable section
set_option maxHeartbeats 3400000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any compatible positive-source suffix is put in the literal unit-axis
form used by the arc gluing construction, by an explicit inner-product
preserving map and a common spatial scale. Its normalized final cost is
exactly the original value divided by the original source norm squared. -/
theorem normalize_positive_data {n : ℕ} (D : Data E n) (hY : D.x 0 ≠ 0)
    (hz : ∀ i,0 ≤ inner ℝ (D.x 0) (D.z i)) (hg : ∀ i,0 ≤ inner ℝ (D.x 0) (D.g i)) :
    ∃ Q : Data (Moreau.SplitSpace E) n,Q.steps=D.steps ∧ Q.x 0=WithLp.toLp 2 (1,0) ∧
      (∀ i,0 ≤ (Q.z i).ofLp.1 ∧ 0 ≤ (Q.g i).ofLp.1) ∧
      ∀ i,Q.d i+‖Q.g i‖^2/2=(D.d i+‖D.g i‖^2/2)/‖D.x 0‖^2 := by
  let Y := D.x 0
  have hnorm : 0<‖Y‖ := norm_pos_iff.mpr hY
  let y := ‖Y‖⁻¹ • Y
  have hynorm : ‖y‖=1 := by
    dsimp only [y]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hnorm),inv_mul_cancel₀ hnorm.ne']
  have hyinner : inner ℝ y y=1 := by rw [real_inner_self_eq_norm_sq,hynorm]; norm_num
  let L : E →ₗ[ℝ] Moreau.SplitSpace E := align (LinearMap.id : E →ₗ[ℝ] E) y (1:ℝ)
  have hinner : ∀ v w,inner ℝ (L v) (L w)=inner ℝ v w := fun v w =>
    align_inner (LinearMap.id : E →ₗ[ℝ] E) y (1:ℝ) hyinner (by norm_num) v w
  let U : E →ₗᵢ[ℝ] Moreau.SplitSpace E :=
    { toLinearMap := L
      norm_map' := fun v => by
        have hh := hinner v v
        rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hh
        nlinarith only [hh,norm_nonneg (L v),norm_nonneg v] }
  have hcoordinate (v : E) : (U v).ofLp.1=‖Y‖⁻¹*inner ℝ Y v := by
    change inner ℝ y v • (1:ℝ)=_
    simp only [y,real_inner_smul_left,smul_eq_mul,mul_one]
  let Q := (D.scale n ‖Y‖⁻¹).isometry U
  refine ⟨Q,rfl,?_,?_,?_⟩
  · change L y=WithLp.toLp 2 (1,0)
    exact align_distinguished (LinearMap.id : E →ₗ[ℝ] E) y (1:ℝ) hyinner
  · intro i
    constructor
    · change 0 ≤ (U (‖Y‖⁻¹ • D.z i)).ofLp.1
      rw [hcoordinate,real_inner_smul_right]
      exact mul_nonneg (inv_nonneg.mpr hnorm.le) (mul_nonneg (inv_nonneg.mpr hnorm.le) (hz i))
    · change 0 ≤ (U (‖Y‖⁻¹ • D.g i)).ofLp.1
      rw [hcoordinate,real_inner_smul_right]
      exact mul_nonneg (inv_nonneg.mpr hnorm.le) (mul_nonneg (inv_nonneg.mpr hnorm.le) (hg i))
  · intro i
    change ‖Y‖⁻¹^2*D.d i+‖U (‖Y‖⁻¹ • D.g i)‖^2/2=(D.d i+‖D.g i‖^2/2)/‖Y‖^2
    rw [U.norm_map,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hnorm)]
    ring

end
end SilverAudit.Trajectory
