-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighPhase
import SilverAudit.HighSignedSuffix

namespace SilverAudit.HighInterpolation
open HighParameters HighAffine HighNeighborhood SignedIntervals
noncomputable section
set_option maxHeartbeats 0
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

def phaseSchedule (gaps : Fin 8 → List ℝ) (steps : Fin 8 → ℝ) : List ℝ :=
  (List.ofFn (fun i => gaps i++[steps i])).flatten

def phasePoints (θ : Param) (T : Vector →ₗ[ℝ] E) (a : ℝ) : Fin 9 → E :=
  ![T (position θ 0),T (position θ 1),T (position θ 2),T (position θ 3),
    T (position θ 4),T (position θ 5),T (position θ 6),T (position θ 7),
    (rq/a) • T HighNeighborhood.Y]

theorem phasePoints_castSucc (θ : Param) (T : Vector →ₗ[ℝ] E) (a : ℝ) (i : Fin 8) :
    phasePoints θ T a i.castSucc=T (position θ i) := by fin_cases i <;> rfl

theorem eight_phase_trajectory (θ : Param) (T : Vector →ₗ[ℝ] E) (P : Moreau.Epigraph E)
    (gaps : Fin 8 → List ℝ) (steps : Fin 8 → ℝ) (η a : ℝ) (dl dr : Fin 8 → ℝ)
    (hμ : 0 < θ 15) (hu : θ 5 ≠ 0) (ha : a ≠ 0)
    (hgap : ∀ i, gap θ i=θ 15*(1+prefixMax (gaps i)))
    (hneg : ∀ i, θ 15*negativeMass (gaps i) ≤ η)
    (hphase : ∀ i : Fin 7, phase θ i=θ 15*((gaps i.castSucc).sum+steps i.castSucc))
    (hfinal : gap θ 7+θ 5/a=θ 15*((gaps 7).sum+steps 7))
    (hl : ∀ i, Moreau.Supports P (T (shifted θ η i)) (dl i) (θ 15 • T (gradient θ i)))
    (hr : ∀ i, Moreau.Supports P (T (endpoint θ i 1)) (dr i) (θ 15 • T (gradient θ i))) :
    SignedPhase.run (phaseSchedule gaps steps) (Moreau.gradient P) (T (position θ 0))=
      (rq/a) • T HighNeighborhood.Y ∧
    (∀ (i : Fin 8) (p : List ℝ), p.IsPrefix (gaps i) →
      Moreau.gradient P (T (position θ i)-p.sum • (θ 15 • T (gradient θ i)))=θ 15 • T (gradient θ i)) ∧
    ∀ (i : Fin 8) (p : List ℝ), p.IsPrefix (gaps i) →
      SignedPhase.run (((List.ofFn (fun j => gaps j++[steps j])).take i.val).flatten++p)
        (Moreau.gradient P) (T (position θ 0))=
        T (position θ i)-p.sum • (θ 15 • T (gradient θ i)) := by
  have ht (i : Fin 8) : SignedPhase.run (gaps i++[steps i]) (Moreau.gradient P)
      (phasePoints θ T a i.castSucc)=phasePoints θ T a i.succ := by
    fin_cases i
    · exact phase_transition θ T P 0 (gaps 0) (steps 0) η (dl 0) (dr 0)
        hμ (hgap 0) (hneg 0) (hphase 0) (hl 0) (hr 0)
    · exact phase_transition θ T P 1 (gaps 1) (steps 1) η (dl 1) (dr 1)
        hμ (hgap 1) (hneg 1) (hphase 1) (hl 1) (hr 1)
    · exact phase_transition θ T P 2 (gaps 2) (steps 2) η (dl 2) (dr 2)
        hμ (hgap 2) (hneg 2) (hphase 2) (hl 2) (hr 2)
    · exact phase_transition θ T P 3 (gaps 3) (steps 3) η (dl 3) (dr 3)
        hμ (hgap 3) (hneg 3) (hphase 3) (hl 3) (hr 3)
    · exact phase_transition θ T P 4 (gaps 4) (steps 4) η (dl 4) (dr 4)
        hμ (hgap 4) (hneg 4) (hphase 4) (hl 4) (hr 4)
    · exact phase_transition θ T P 5 (gaps 5) (steps 5) η (dl 5) (dr 5)
        hμ (hgap 5) (hneg 5) (hphase 5) (hl 5) (hr 5)
    · exact phase_transition θ T P 6 (gaps 6) (steps 6) η (dl 6) (dr 6)
        hμ (hgap 6) (hneg 6) (hphase 6) (hl 6) (hr 6)
    · exact final_phase_transition θ T P (gaps 7) (steps 7) η (dl 7) (dr 7) a hu ha
        hμ (hgap 7) (hneg 7) hfinal (hl 7) (hr 7)
  have hg (i : Fin 8) (p : List ℝ) (hp : p.IsPrefix (gaps i)) :=
    (normalized_phase θ T P i (gaps i) (steps i) η (dl i) (dr i)
      hμ (hgap i) (hneg i) (hl i) (hr i)).1 p hp
  refine ⟨SignedPhase.run_chain 8 (fun i => gaps i++[steps i]) (Moreau.gradient P) (phasePoints θ T a) ht,hg,?_⟩
  intro i p hp
  have hpre := SignedPhase.run_chain_prefix 8 (fun j => gaps j++[steps j])
    (Moreau.gradient P) (phasePoints θ T a) ht i.castSucc
  change SignedPhase.run (((List.ofFn (fun j => gaps j++[steps j])).take i.val).flatten)
    (Moreau.gradient P) (T (position θ 0))=phasePoints θ T a i.castSucc at hpre
  rw [phasePoints_castSucc] at hpre
  rw [SignedPhase.run_append,hpre]
  apply SignedPhase.run_constant_prefix
  intro q hq
  exact hg i q (hq.trans hp)

end
end SilverAudit.HighInterpolation

