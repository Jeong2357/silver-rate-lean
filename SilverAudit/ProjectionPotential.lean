-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ConvexProjection
import SilverAudit.MoreauSmooth
import SilverAudit.WorstCaseBasics

namespace SilverAudit.ProjectionPotential
open Set
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

def indicatorEpigraph (K : Set E) (hc : IsClosed K) (hv : Convex ℝ K) (hz : (0 : E) ∈ K) :
    Moreau.Epigraph E where
  carrier := K ×ˢ Ici 0
  closed := hc.prod isClosed_Ici
  convex := hv.prod (convex_Ici (0 : ℝ))
  nonnegative _ h := h.2
  zero_mem := ⟨hz,show (0 : ℝ) ≤ 0 from le_rfl⟩
  upward p hp s hs := ⟨hp.1,hp.2.trans hs⟩

def potential (K : Set E) (hc : IsClosed K) (hv : Convex ℝ K) (hz : (0 : E) ∈ K) (x : E) : ℝ :=
  (1/2)*‖x‖^2-Moreau.envelope (indicatorEpigraph K hc hv hz) x

theorem projection_supports (K : Set E) (hc : IsClosed K) (hv : Convex ℝ K) (hz : (0 : E) ∈ K)
    (x : E) :
    let p := ConvexProjection.project K ⟨0,hz⟩ hc hv x
    Moreau.Supports (indicatorEpigraph K hc hv hz) p 0 (x-p) := by
  dsimp only [Moreau.Supports,indicatorEpigraph]
  refine ⟨⟨ConvexProjection.project_mem K ⟨0,hz⟩ hc hv x,show (0 : ℝ) ≤ 0 from le_rfl⟩,fun q hq => ?_⟩
  have h := ConvexProjection.project_normal K ⟨0,hz⟩ hc hv x q.1 hq.1
  change 0+inner ℝ (x-ConvexProjection.project K ⟨0,hz⟩ hc hv x) (q.1-ConvexProjection.project K ⟨0,hz⟩ hc hv x) ≤ q.2
  simpa only [zero_add] using h.trans hq.2

theorem indicator_envelope (K : Set E) (hc : IsClosed K) (hv : Convex ℝ K) (hz : (0 : E) ∈ K)
    (x : E) :
    let p := ConvexProjection.project K ⟨0,hz⟩ hc hv x
    Moreau.gradient (indicatorEpigraph K hc hv hz) x=x-p ∧
    Moreau.envelope (indicatorEpigraph K hc hv hz) x=‖x-p‖^2/2 := by
  let p := ConvexProjection.project K ⟨0,hz⟩ hc hv x
  have h := Moreau.envelope_interpolates (indicatorEpigraph K hc hv hz) p (x-p) 0
    (projection_supports K hc hv hz x)
  simpa only [add_sub_cancel,zero_add] using h

theorem potential_formula (K : Set E) (hc : IsClosed K) (hv : Convex ℝ K) (hz : (0 : E) ∈ K)
    (x : E) :
    let p := ConvexProjection.project K ⟨0,hz⟩ hc hv x
    potential K hc hv hz x=inner ℝ x p-‖p‖^2/2 := by
  rw [potential,(indicator_envelope K hc hv hz x).2,norm_sub_sq_real]
  ring

theorem potential_hasGradientAt (K : Set E) (hc : IsClosed K) (hv : Convex ℝ K) (hz : (0 : E) ∈ K)
    (x : E) : HasGradientAt (potential K hc hv hz)
      (ConvexProjection.project K ⟨0,hz⟩ hc hv x) x := by
  have hq := (Problem.quadratic_hasGradientAt (E := E) 1 x).hasFDerivAt
  simp only [one_smul] at hq
  have he := (Moreau.envelope_hasGradientAt (indicatorEpigraph K hc hv hz) x).hasFDerivAt
  rw [(indicator_envelope K hc hv hz x).1] at he
  have h := hq.sub he
  rw [← map_sub,sub_sub_cancel] at h
  exact h

theorem potential_nonnegative (K : Set E) (hc : IsClosed K) (hv : Convex ℝ K) (hz : (0 : E) ∈ K)
    (x : E) : 0 ≤ potential K hc hv hz x := by
  have h := Moreau.minimizingPair_min (indicatorEpigraph K hc hv hz) x (0,0)
    (indicatorEpigraph K hc hv hz).zero_mem
  dsimp [Moreau.objective] at h
  rw [sub_zero,zero_add] at h
  unfold potential
  linarith

theorem potential_bound (K : Set E) (hc : IsClosed K) (hv : Convex ℝ K) (hz : (0 : E) ∈ K)
    (c : ℝ) (hb : ∀ w ∈ K, ‖w‖ ≤ c) (x : E) : potential K hc hv hz x ≤ c*‖x‖ := by
  let p := ConvexProjection.project K ⟨0,hz⟩ hc hv x
  rw [potential_formula]
  have h := real_inner_le_norm x p
  have hc := hb p (ConvexProjection.project_mem K ⟨0,hz⟩ hc hv x)
  nlinarith [mul_le_mul_of_nonneg_left hc (norm_nonneg x),sq_nonneg ‖p‖]

theorem potential_zero (K : Set E) (hc : IsClosed K) (hv : Convex ℝ K) (hz : (0 : E) ∈ K) :
    potential K hc hv hz 0=0 := by simp [potential,Moreau.envelope_zero]

end
end SilverAudit.ProjectionPotential
