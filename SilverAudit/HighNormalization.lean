-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TrajectoryData

namespace SilverAudit.Trajectory
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def SourceBounds {n : ℕ} (D : Data E n) (H : ℝ) : Prop :=
  ∀ i, 0 ≤ inner ℝ (D.x 0) (D.z i) ∧ 0 ≤ inner ℝ (D.x 0) (D.g i) ∧
    inner ℝ (D.x 0) (D.g i) ≤ 11*‖D.x 0‖^2/(10*H) ∧
    3*inner ℝ (D.x 0) (D.z i)/(7*H) ≤ D.d i

theorem normalization_coefficients (q μ H H₂ a₂ r : ℝ)
    (hq : q ≠ 0) (hμ : μ ≠ 0) (hH : H ≠ 0) (hH₂ : H₂ ≠ 0)
    (ha₂ : a₂ ≠ 0) (hr : r ≠ 0) :
    let A := a₂*r/q
    let β := μ*a₂*H/H₂
    r⁻¹*A⁻¹*(11*r^2/(10*H))=μ*(11*q/(10*H₂))/β ∧
    (μ*(3*q/(7*β*H₂)))*(r⁻¹*A⁻¹)=A⁻¹^2*(3/(7*H)) := by
  dsimp
  constructor <;> field_simp <;> ring

/-- The suffix interface after the exact spatial normalization in the paper. -/
theorem normalize_source (n : ℕ) (D : Data E n) (hX : D.x 0 ≠ 0)
    (q μ H H₂ a₂ : ℝ) (hq : 0 < q) (hμ : 0 < μ) (hH : 0 < H)
    (hH₂ : 0 < H₂) (ha₂ : 0 < a₂) (hb : SourceBounds D H) :
    let A := a₂*‖D.x 0‖/q
    let β := μ*a₂*H/H₂
    let Y := ‖D.x 0‖⁻¹ • D.x 0
    let N := D.scale n A⁻¹
    0 < A ∧ 0 < β ∧ inner ℝ Y Y=1 ∧ N.x 0=(q/a₂) • Y ∧
    ∀ i, 0 ≤ inner ℝ Y (N.z i) ∧ 0 ≤ inner ℝ Y (N.g i) ∧
      inner ℝ Y (N.g i) ≤ μ*(11*q/(10*H₂))/β ∧
      μ*(3*q/(7*β*H₂))*inner ℝ Y (N.z i) ≤ N.d i := by
  let r := ‖D.x 0‖
  let A := a₂*r/q
  let β := μ*a₂*H/H₂
  let Y := r⁻¹ • D.x 0
  have hr : 0 < r := norm_pos_iff.mpr hX
  have hA : 0 < A := div_pos (mul_pos ha₂ hr) hq
  have hβ : 0 < β := div_pos (mul_pos (mul_pos hμ ha₂) hH) hH₂
  have hunit : inner ℝ Y Y=1 := by
    change inner ℝ (r⁻¹ • D.x 0) (r⁻¹ • D.x 0)=1
    rw [Moreau.inner_scale,real_inner_self_eq_norm_sq]
    change r⁻¹^2*r^2=1
    field_simp
  have hstart : A⁻¹ • D.x 0=(q/a₂) • Y := by
    dsimp [Y]
    rw [smul_smul]
    congr 1
    dsimp [A]
    field_simp
  refine ⟨hA,hβ,hunit,hstart,fun i => ?_⟩
  have he (v : E) : inner ℝ Y (A⁻¹ • v)=(r⁻¹*A⁻¹)*inner ℝ (D.x 0) v := by
    dsimp [Y]
    rw [real_inner_smul_left,real_inner_smul_right]
    ring
  change 0 ≤ inner ℝ Y (A⁻¹ • D.z i) ∧ 0 ≤ inner ℝ Y (A⁻¹ • D.g i) ∧
    inner ℝ Y (A⁻¹ • D.g i) ≤ μ*(11*q/(10*H₂))/β ∧
    μ*(3*q/(7*β*H₂))*inner ℝ Y (A⁻¹ • D.z i) ≤ A⁻¹^2*D.d i
  simp only [he]
  have hc : 0 ≤ r⁻¹*A⁻¹ := mul_nonneg (inv_nonneg.mpr hr.le) (inv_nonneg.mpr hA.le)
  have hcoeff := normalization_coefficients q μ H H₂ a₂ r hq.ne' hμ.ne' hH.ne' hH₂.ne' ha₂.ne' hr.ne'
  change (r⁻¹*A⁻¹)*(11*r^2/(10*H))=μ*(11*q/(10*H₂))/β ∧
    (μ*(3*q/(7*β*H₂)))*(r⁻¹*A⁻¹)=A⁻¹^2*(3/(7*H)) at hcoeff
  refine ⟨mul_nonneg hc (hb i).1,mul_nonneg hc (hb i).2.1,?_,?_⟩
  · rw [← hcoeff.1]
    exact mul_le_mul_of_nonneg_left (hb i).2.2.1 hc
  · rw [← mul_assoc,hcoeff.2,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg A⁻¹)
    have he' : (3/(7*H))*inner ℝ (D.x 0) (D.z i)=
        3*inner ℝ (D.x 0) (D.z i)/(7*H) := by ring
    rw [he']
    exact (hb i).2.2.2

end
end SilverAudit.Trajectory
