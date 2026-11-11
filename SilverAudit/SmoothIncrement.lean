-- SPDX-License-Identifier: GPL-3.0-only
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue

namespace SilverAudit.SmoothIncrement
open Set Filter
open scoped Topology ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linear approximation controls differences of any two nearby points,
with error proportional to their distance rather than distance to the origin. -/
theorem uniform_increment {f : E → ℝ} (hf : ContDiffAt ℝ 1 f 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : E, ‖x‖ < δ → ‖y‖ < δ →
      |f y-f x-(fderiv ℝ f 0) (y-x)| ≤ ε*‖y-x‖ := by
  have hc := hf.continuousAt_fderiv (by norm_num)
  have hb : ∀ᶠ x in nhds (0 : E), ‖fderiv ℝ f x-fderiv ℝ f 0‖ < ε := by
    simpa only [Metric.mem_ball,dist_eq_norm] using
      hc.tendsto.eventually (Metric.ball_mem_nhds (fderiv ℝ f 0) hε)
  have hd : ∀ᶠ x in nhds (0 : E), DifferentiableAt ℝ f x := by
    filter_upwards [hf.eventually (by norm_num)] with x hx
    exact hx.differentiableAt (by norm_num)
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp (hd.and hb)
  refine ⟨δ,hδ,fun x y hx hy => ?_⟩
  let L := fderiv ℝ f 0
  let g := fun x => f x-L x
  have hg (z : E) (hz : z ∈ Metric.ball 0 δ) : HasFDerivAt g (fderiv ℝ f z-L) z :=
    (hh hz).1.hasFDerivAt.sub L.hasFDerivAt
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z hz => (hg z hz).differentiableAt)
    (fun z hz => by rw [(hg z hz).fderiv]; exact (hh hz).2.le)
    (convex_ball (0 : E) δ) (by simpa using hx) (by simpa using hy)
  have he : g y-g x=f y-f x-L (y-x) := by dsimp [g]; rw [map_sub]; ring
  simpa only [he,Real.norm_eq_abs] using h

end
end SilverAudit.SmoothIncrement
