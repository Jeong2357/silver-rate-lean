-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighWitness
import SilverAudit.HighNormalization

namespace SilverAudit.HighInterpolation
open HighParameters HighAffine HighNeighborhood GramRealization SignedIntervals Trajectory
noncomputable section
set_option maxHeartbeats 800000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def beforePhase (gaps : Fin 8 → List ℝ) (steps : Fin 8 → ℝ) (i : Fin 8) : List ℝ :=
  ((List.ofFn (fun j => gaps j++[steps j])).take i.val).flatten

def ClockInterface (θ : Param) (rows : List (Extended E × ℝ)) (X z g : Extended E) : Prop :=
  0 ≤ Inner.inner ℝ X z ∧ 0 ≤ Inner.inner ℝ X g ∧
  Inner.inner ℝ X g ≤ 11*θ 15*‖X‖^2/(10*H1 θ) ∧
  (3*θ 15/(7*H1 θ))*Inner.inner ℝ X z ≤ Moreau.planeMaximum rows z

/-- The complete physical function and every query in the eight phases and suffix. -/
structure Witness (θ : Param) (ξ : Coordinates) (n : ℕ) (D : Data E n)
    (a₂ : ℝ) (gaps : Fin 8 → List ℝ) (steps : Fin 8 → ℝ) where
  rows : List (Extended E × ℝ)
  offsets : ∀ r ∈ rows, 0 ≤ r.2
  source : Extended E
  phasePoint : Fin 8 → Extended E
  phaseGrad : Fin 8 → Extended E
  nonzero : source ≠ 0
  source_norm : ‖source‖^2=(a₂*‖D.x 0‖/rq)^2*sourceNorm θ ξ
  phase_trace : ∀ (i : Fin 8) (p : List ℝ), p.IsPrefix (gaps i) →
    SignedPhase.run (beforePhase gaps steps i++p) (Moreau.gradient (Moreau.planeEpigraph rows offsets)) source=
      phasePoint i-p.sum • phaseGrad i
  phase_gradient : ∀ (i : Fin 8) (p : List ℝ), p.IsPrefix (gaps i) →
    Moreau.gradient (Moreau.planeEpigraph rows offsets) (phasePoint i-p.sum • phaseGrad i)=phaseGrad i
  phase_interface : ∀ (i : Fin 8) (p : List ℝ), p.IsPrefix (gaps i) →
    ClockInterface θ rows source (phasePoint i-phaseGrad i-p.sum • phaseGrad i) (phaseGrad i)
  suffix_trace : ∀ i : Fin (n+1),
    SignedPhase.run (phaseSchedule gaps steps++(List.ofFn D.steps).take i.val)
      (Moreau.gradient (Moreau.planeEpigraph rows offsets)) source=embedOld (D.x i)
  suffix_values : ∀ i, Moreau.planeMaximum rows (embedOld (D.z i))=D.d i ∧
    Moreau.gradient (Moreau.planeEpigraph rows offsets) (embedOld (D.x i))=embedOld (D.g i) ∧
    Moreau.envelope (Moreau.planeEpigraph rows offsets) (embedOld (D.x i))=D.d i+‖D.g i‖^2/2
  suffix_interface : ∀ i, ClockInterface θ rows source (embedOld (D.z i)) (embedOld (D.g i))

theorem physical_signed_witness (θ : Param) (ξ : Coordinates) (ε ν η a₂ H₃ : ℝ)
    (hp : ParametersPositive θ) (hf : FiniteConditions θ ξ) (ha : AuxGood θ ξ ε ν)
    (hshift : ShiftGood θ ξ η) (hμ : 0 < θ 15) (ha₂ : 0 < a₂) (hH₃ : 0 < H₃)
    (hmax : θ 15*a₂*H₃/H2 θ ≤ rq+ε) (hη : 0 ≤ η) (hν : 0 ≤ ν)
    (hηb : η ≤ ν*(θ 15*a₂*H₃/H2 θ))
    (n : ℕ) (D : Data E n) (hX : D.x 0 ≠ 0) (hb : SourceBounds D H₃)
    (gaps : Fin 8 → List ℝ) (steps : Fin 8 → ℝ)
    (hgap : ∀ i, gap θ i=θ 15*(1+prefixMax (gaps i)))
    (hneg : ∀ i, θ 15*negativeMass (gaps i) ≤ η)
    (hphase : ∀ i : Fin 7, phase θ i=θ 15*((gaps i.castSucc).sum+steps i.castSucc))
    (hfinal : gap θ 7+θ 5/a₂=θ 15*((gaps 7).sum+steps 7)) :
    Nonempty (Witness θ ξ n D a₂ gaps steps) := by
  let A := a₂*‖D.x 0‖/rq
  let β := θ 15*a₂*H₃/H2 θ
  let Y := ‖D.x 0‖⁻¹ • D.x 0
  let N := D.scale n A⁻¹
  obtain ⟨hA,hβ,hY,hstart,hbounds⟩ := normalize_source n D hX rq (θ 15) H₃ (H2 θ) a₂
    rq_positive hμ hH₃ hp.2.2.2.1 ha₂ hb
  change 0 < A at hA
  change 0 < β at hβ
  change Inner.inner ℝ Y Y=1 at hY
  change N.x 0=(rq/a₂) • Y at hstart
  obtain ⟨T,hr,hψc,hψv,hψz,hψn,hfv,hfg,hfl,hfz,hfn,hnorm,hnonzero,ht,hg,hvisit,hif,hold,horth⟩ :=
    normalized_signed_witness θ ξ ε ν β η a₂ hp hf ha hshift hμ hβ hmax hη hν hηb
      ha₂.ne' Y hY (n+1) N.z N.g N.d N.nonnegative N.origin N.supports
      (fun i => (hbounds i).2.1) (fun i => (hbounds i).1)
      (fun i => (hbounds i).2.2.2) (fun i => (hbounds i).2.2.1)
      gaps steps hgap hneg hphase hfinal
  let rows := mergedRows θ T (n+1) N.z N.g N.d
  let P := Moreau.planeEpigraph rows hr
  let scaledRows := Moreau.scaleRows A rows
  let hscaled := Moreau.scaleRows_nonnegative A rows hr
  let Q := Moreau.planeEpigraph scaledRows hscaled
  let L : E →ₗ[ℝ] Extended E := oldEmbedding
  have hundo (v : E) : A • L (A⁻¹ • v)=L v := by rw [map_smul,smul_smul,mul_inv_cancel₀ hA.ne',one_smul]
  have hpair (i : Fin (n+1)) : L (N.z i)+L (N.g i)=L (N.x i) := by rw [N.split,map_add]
  have holdgrad (i : Fin (n+1)) : Moreau.gradient Q (L (D.x i))=L (D.g i) := by
    rw [← hundo (D.x i)]
    rw [(Moreau.envelope_scale A hA.ne' rows hr _).1]
    have he : Moreau.gradient P (L (N.x i))=L (N.g i) := by
      rw [← hpair]
      exact (hold i).2.1
    change A • Moreau.gradient P (L (N.x i))=L (D.g i)
    rw [he]
    exact hundo (D.g i)
  have hvalue (i : Fin (n+1)) : Moreau.planeMaximum scaledRows (L (D.z i))=D.d i := by
    rw [← hundo (D.z i),Moreau.planeMaximum_scale]
    have he : Moreau.planeMaximum rows (L (N.z i))=N.d i := (hold i).1
    change A^2*Moreau.planeMaximum rows (L (N.z i))=D.d i
    rw [he]
    change A^2*(A⁻¹^2*D.d i)=D.d i
    field_simp
  have hfun (i : Fin (n+1)) : Moreau.envelope Q (L (D.x i))=D.d i+‖D.g i‖^2/2 := by
    rw [← hundo (D.x i),(Moreau.envelope_scale A hA.ne' rows hr _).2]
    have he : Moreau.envelope P (L (N.x i))=N.d i+‖N.g i‖^2/2 := by
      rw [← hpair]
      exact (hold i).2.2
    change A^2*Moreau.envelope P (L (N.x i))=_
    rw [he]
    change A^2*(A⁻¹^2*D.d i+‖A⁻¹ • D.g i‖^2/2)=_
    rw [Moreau.norm_sq_scale]
    field_simp
  have htarget : SignedPhase.run (phaseSchedule gaps steps) (Moreau.gradient Q)
      (A • T (position θ 0))=L (D.x 0) := by
    rw [Moreau.run_envelope_scale A hA.ne' rows hr,ht]
    have he : (rq/a₂) • embedOld (H := EuclideanSpace ℝ (Fin 8)) Y=L (N.x 0) := by
      rw [hstart,map_smul]; rfl
    rw [he]
    exact hundo (D.x 0)
  refine ⟨⟨scaledRows,hscaled,A • T (position θ 0),
    (fun i => A • T (position θ i)),(fun i => A • (θ 15 • T (gradient θ i))),
    smul_ne_zero hA.ne' hnonzero,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [Moreau.norm_sq_scale,hnorm]
  · intro i p hpre
    rw [Moreau.run_envelope_scale A hA.ne' rows hr]
    have hv : SignedPhase.run (beforePhase gaps steps i++p) (Moreau.gradient P) (T (position θ 0))=
        T (position θ i)-p.sum • (θ 15 • T (gradient θ i)) := hvisit i p hpre
    rw [hv]
    module
  · intro i p hpre
    have he : A • T (position θ i)-p.sum • (A • (θ 15 • T (gradient θ i)))=
        A • (T (position θ i)-p.sum • (θ 15 • T (gradient θ i))) := by module
    rw [he,(Moreau.envelope_scale A hA.ne' rows hr _).1,hg i p hpre]
  · intro i p hpre
    have hh := hif i p hpre
    have hu : Inner.inner ℝ (T (position θ 0)) (θ 15 • T (gradient θ i)) ≤
        (11*θ 15/(10*H1 θ))*‖T (position θ 0)‖^2 := by
      convert hh.2.2.1 using 1 <;> ring
    have hs := Moreau.interface_scale A (3*θ 15/(7*H1 θ)) (11*θ 15/(10*H1 θ)) rows
      (T (position θ 0)) (T (position θ i)-(θ 15 • T (gradient θ i))-p.sum • (θ 15 • T (gradient θ i)))
      (θ 15 • T (gradient θ i)) hh.1 hh.2.1 hu hh.2.2.2
    have he : A • T (position θ i)-A • (θ 15 • T (gradient θ i))-
        p.sum • (A • (θ 15 • T (gradient θ i)))=
        A • (T (position θ i)-(θ 15 • T (gradient θ i))-p.sum • (θ 15 • T (gradient θ i))) := by module
    change ClockInterface θ scaledRows (A • T (position θ 0)) _ _
    unfold ClockInterface
    rw [he]
    refine ⟨hs.1,hs.2.1,?_,hs.2.2.2⟩
    convert hs.2.2.1 using 1 <;> ring
  · intro i
    rw [SignedPhase.run_append,htarget]
    exact D.follow n L (Moreau.gradient Q) holdgrad i
  · intro i
    exact ⟨hvalue i,holdgrad i,hfun i⟩
  · intro i
    have hz : Inner.inner ℝ (A • T (position θ 0)) (embedOld (D.z i))=0 := by
      rw [real_inner_smul_left,horth,mul_zero]
    have hg' : Inner.inner ℝ (A • T (position θ 0)) (embedOld (D.g i))=0 := by
      rw [real_inner_smul_left,horth,mul_zero]
    unfold ClockInterface
    rw [hz,hg',mul_zero]
    refine ⟨le_rfl,le_rfl,?_,Moreau.planeMaximum_nonnegative _ _⟩
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hμ.le) (sq_nonneg _))
      (mul_nonneg (by norm_num) hp.2.2.1.le)

end
end SilverAudit.HighInterpolation
