-- SPDX-License-Identifier: GPL-3.0-only
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

namespace SilverAudit
open scoped RealInnerProductSpace

/-- The algebraic induction step in the gain-free collapse argument. -/
theorem gainfree_scalar_collapse
    (L R b vv ww vw vg vf wg wf gg gf ff : ℝ)
    (hb : b ≠ 0)
    (hsplit : b * (L + R + b) = L * R)
    (h0 : vv = ww)
    (h1 : vv - vw + b * (vg - wg) = 0)
    (h2 : vw - ww - R * (vf - wf) = 0)
    (h3 : vg - vf + b * (gg - gf) = 0)
    (h4 : wg - wf - R * (gf - ff) = 0) :
    vv + 2 * (L + b) * vg + (L + b)^2 * gg =
      ww + 2 * (L + b) * wf + (L + b)^2 * ff := by
  have hRb : R - b ≠ 0 := by
    intro h
    have he : R = b := sub_eq_zero.mp h
    have hs := hsplit
    rw [he] at hs
    have hz : b * b = 0 := by nlinarith only [hs]
    exact hb ((mul_self_eq_zero.mp hz))
  have ht : (L + b) * (R - b) - 2 * b * R = 0 := by
    linear_combination -hsplit
  have hx : (R - b)^2 *
      (vv + 2 * (L + b) * vg + (L + b)^2 * gg -
        (ww + 2 * (L + b) * wf + (L + b)^2 * ff)) = 0 := by
    linear_combination
      (R + b)^2 * h0 - 4 * R * b * h1 - 4 * R * b * h2 +
      4 * R^2 * b * h3 - 4 * R * b^2 * h4 +
      ((L + b) * (R - b) * (gg - ff) + 2 * R * b * (gg - ff) +
        2 * (R - b) * (vg - wf)) * ht
  exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ hRb))

/-- Orthogonality plus a zero-gain split preserves the squared norm.
The hypotheses are precisely the local induction invariants in high.tex. -/
theorem gainfree_norm_collapse
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V W G F : E) (L R b : ℝ)
    (hb : b ≠ 0)
    (hsplit : b * (L + R + b) = L * R)
    (hnorm : ‖V‖^2 = ‖W‖^2)
    (h1 : ⟪V - W, V + b • G⟫ = 0)
    (h2 : ⟪V - W, W - R • F⟫ = 0)
    (h3 : ⟪G - F, V + b • G⟫ = 0)
    (h4 : ⟪G - F, W - R • F⟫ = 0) :
    ‖V + (L + b) • G‖^2 = ‖W + (L + b) • F‖^2 := by
  have h0 : ⟪V,V⟫ = ⟪W,W⟫ := by simpa only [real_inner_self_eq_norm_sq] using hnorm
  simp only [inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_right] at h1 h2 h3 h4
  have hi := gainfree_scalar_collapse L R b ⟪V,V⟫ ⟪W,W⟫ ⟪V,W⟫
    ⟪V,G⟫ ⟪V,F⟫ ⟪W,G⟫ ⟪W,F⟫ ⟪G,G⟫ ⟪G,F⟫ ⟪F,F⟫
    hb hsplit h0
    (by rw [← real_inner_comm W V] at h1; linarith)
    (by linarith)
    (by simpa only [real_inner_comm G V, real_inner_comm F V,
      real_inner_comm F G, mul_sub] using h3)
    (by simpa only [real_inner_comm G W, real_inner_comm F W, mul_sub] using h4)
  simpa only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right, real_inner_self_eq_norm_sq, mul_assoc] using hi

end SilverAudit
