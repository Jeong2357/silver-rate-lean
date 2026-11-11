-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighShift
import SilverAudit.SignedPhase

namespace SilverAudit.HighInterpolation
open HighParameters HighAffine HighNeighborhood SignedIntervals
noncomputable section
set_option maxHeartbeats 0
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem map_endpoint (θ : Param) (T : Vector →ₗ[ℝ] E) (i : Fin 8) (e : Fin 2) :
    T (endpoint θ i e)=T (position θ i)-(if e=0 then θ 15 else gap θ i) • T (gradient θ i) := by
  have he : endpoint θ i e=position θ i-(if e=0 then θ 15 else gap θ i) • gradient θ i := rfl
  rw [he,map_sub,map_smul]

theorem map_shifted (θ : Param) (T : Vector →ₗ[ℝ] E) (η : ℝ) (i : Fin 8) :
    T (shifted θ η i)=T (endpoint θ i 0)+η • T (gradient θ i) := by
  have he : shifted θ η i=endpoint θ i 0+η • gradient θ i := rfl
  rw [he,map_add,map_smul]

variable [ProperSpace E]

theorem normalized_phase (θ : Param) (T : Vector →ₗ[ℝ] E) (P : Moreau.Epigraph E)
    (i : Fin 8) (h : List ℝ) (step η dleft dright : ℝ)
    (hμ : 0 < θ 15) (hgap : gap θ i=θ 15*(1+prefixMax h)) (hneg : θ 15*negativeMass h ≤ η)
    (hleft : Moreau.Supports P (T (shifted θ η i)) dleft (θ 15 • T (gradient θ i)))
    (hright : Moreau.Supports P (T (endpoint θ i 1)) dright (θ 15 • T (gradient θ i))) :
    (∀ p : List ℝ, p.IsPrefix h → Moreau.gradient P
      (T (position θ i)-p.sum • (θ 15 • T (gradient θ i)))=θ 15 • T (gradient θ i)) ∧
    SignedPhase.run (h++[step]) (Moreau.gradient P) (T (position θ i))=
      T (position θ i)-(h.sum+step) • (θ 15 • T (gradient θ i)) := by
  have hl : T (shifted θ η i)=T (position θ i)-(θ 15 • T (gradient θ i))-
      (-η/θ 15) • (θ 15 • T (gradient θ i)) := by
    rw [map_shifted,map_endpoint]
    simp only [ite_true]
    rw [smul_smul,div_mul_cancel₀ _ (ne_of_gt hμ)]
    module
  have hr : T (endpoint θ i 1)=T (position θ i)-(θ 15 • T (gradient θ i))-
      prefixMax h • (θ 15 • T (gradient θ i)) := by
    rw [map_endpoint]
    simp only [show (1 : Fin 2) ≠ 0 by decide,ite_false]
    rw [hgap]
    module
  rw [hl] at hleft
  rw [hr] at hright
  have hn : -η/θ 15 ≤ -negativeMass h := by
    have hh : negativeMass h ≤ η/θ 15 := (le_div_iff₀ hμ).mpr (by nlinarith [hneg])
    simpa only [neg_div] using neg_le_neg hh
  have hg (p : List ℝ) (hp : p.IsPrefix h) := Moreau.gradient_on_line_of_endpoints P
    (T (position θ i)) (θ 15 • T (gradient θ i)) (θ 15 • T (gradient θ i))
    (-η/θ 15) (prefixMax h) p.sum dleft dright
    (hn.trans (SignedPhase.prefix_sum_lower p h hp)) (prefix_sum_le_prefixMax p h hp) hleft hright
  exact ⟨hg,SignedPhase.run_gap_checkpoint h step _ _ _ hg⟩

theorem phase_transition (θ : Param) (T : Vector →ₗ[ℝ] E) (P : Moreau.Epigraph E)
    (i : Fin 7) (h : List ℝ) (step η dleft dright : ℝ)
    (hμ : 0 < θ 15) (hgap : gap θ i.castSucc=θ 15*(1+prefixMax h)) (hneg : θ 15*negativeMass h ≤ η)
    (hphase : phase θ i=θ 15*(h.sum+step))
    (hleft : Moreau.Supports P (T (shifted θ η i.castSucc)) dleft (θ 15 • T (gradient θ i.castSucc)))
    (hright : Moreau.Supports P (T (endpoint θ i.castSucc 1)) dright (θ 15 • T (gradient θ i.castSucc))) :
    SignedPhase.run (h++[step]) (Moreau.gradient P) (T (position θ i.castSucc))=T (position θ i.succ) := by
  rw [(normalized_phase θ T P i.castSucc h step η dleft dright hμ hgap hneg hleft hright).2]
  have hp := EightStage.position_step (gap θ) (HighParameters.pivot θ) (fun j => T (gradient θ j)) i
  have hs : T (position θ i.castSucc)=T (position θ i.succ)+phase θ i • T (gradient θ i.castSucc) := by
    simpa only [mapped_position,phase] using hp
  rw [hs,hphase]
  module

theorem final_phase_transition (θ : Param) (T : Vector →ₗ[ℝ] E) (P : Moreau.Epigraph E)
    (h : List ℝ) (step η dleft dright a : ℝ) (hu : θ 5 ≠ 0) (ha : a ≠ 0)
    (hμ : 0 < θ 15) (hgap : gap θ 7=θ 15*(1+prefixMax h)) (hneg : θ 15*negativeMass h ≤ η)
    (hphase : gap θ 7+θ 5/a=θ 15*(h.sum+step))
    (hleft : Moreau.Supports P (T (shifted θ η 7)) dleft (θ 15 • T (gradient θ 7)))
    (hright : Moreau.Supports P (T (endpoint θ 7 1)) dright (θ 15 • T (gradient θ 7))) :
    SignedPhase.run (h++[step]) (Moreau.gradient P) (T (position θ 7))=(rq/a) • T HighNeighborhood.Y := by
  rw [(normalized_phase θ T P 7 h step η dleft dright hμ hgap hneg hleft hright).2]
  have hx : position θ 7=gap θ 7 • gradient θ 7 := position_last θ
  rw [hx,map_smul]
  have hg : gradient θ 7=-(rq/θ 5) • HighNeighborhood.Y := rfl
  rw [hg,map_smul]
  have he : gap θ 7*(-(rq/θ 5))-(h.sum+step)*θ 15*(-(rq/θ 5))=rq/a := by
    rw [mul_comm (h.sum+step) (θ 15),← hphase]
    field_simp
    ring
  simp only [smul_smul,← sub_smul]
  rw [← mul_assoc,he]

end
end SilverAudit.HighInterpolation
