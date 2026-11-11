-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighTrajectory
import SilverAudit.HighInterface

namespace SilverAudit.HighInterpolation
open HighParameters HighAffine HighNeighborhood GramRealization SignedIntervals
noncomputable section
set_option maxHeartbeats 0
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A finite convex potential and its actual smooth Moreau envelope follow all
eight signed phases and preserve every normalized suffix value and gradient. -/
theorem normalized_signed_witness (θ : Param) (ξ : Coordinates) (ε ν β η a : ℝ)
    (hp : ParametersPositive θ) (hf : FiniteConditions θ ξ) (ha : AuxGood θ ξ ε ν)
    (hshift : ShiftGood θ ξ η) (hμ : 0 < θ 15) (hβ : 0 < β) (hmax : β ≤ rq+ε)
    (hη : 0 ≤ η) (hν : 0 ≤ ν) (hηb : η ≤ ν*β) (ha0 : a ≠ 0)
    (Yold : E) (hY : Inner.inner ℝ Yold Yold=1)
    (n : ℕ) (z g : Fin n → E) (d : Fin n → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hc : ∀ i, d i ≤ Inner.inner ℝ (g i) (z i))
    (hi : ∀ i j, d i+Inner.inner ℝ (g i) (z j-z i) ≤ d j)
    (hgz : ∀ i, 0 ≤ Inner.inner ℝ Yold (g i))
    (hzz : ∀ i, 0 ≤ Inner.inner ℝ Yold (z i))
    (hheight : ∀ i, θ 15*(3*rq/(7*β*H2 θ))*Inner.inner ℝ Yold (z i) ≤ d i)
    (hgslope : ∀ i, Inner.inner ℝ Yold (g i) ≤ θ 15*(11*rq/(10*H2 θ))/β)
    (gaps : Fin 8 → List ℝ) (steps : Fin 8 → ℝ)
    (hgap : ∀ i, gap θ i=θ 15*(1+prefixMax (gaps i)))
    (hneg : ∀ i, θ 15*negativeMass (gaps i) ≤ η)
    (hphase : ∀ i : Fin 7, phase θ i=θ 15*((gaps i.castSucc).sum+steps i.castSucc))
    (hfinal : gap θ 7+θ 5/a=θ 15*((gaps 7).sum+steps 7)) :
    ∃ T : Vector →ₗ[ℝ] Extended E, ∃ hr : ∀ r ∈ mergedRows θ T n z g d, 0 ≤ r.2,
      let rows := mergedRows θ T n z g d
      let P := Moreau.planeEpigraph rows hr
      let ψ := Moreau.planeMaximum rows
      let f := Moreau.envelope P
      let grad := Moreau.gradient P
      Continuous ψ ∧ ConvexOn ℝ Set.univ ψ ∧ ψ 0=0 ∧ (∀ x, 0 ≤ ψ x) ∧
      ConvexOn ℝ Set.univ f ∧ (∀ x, HasGradientAt f (grad x) x) ∧
      (∀ x y, ‖grad x-grad y‖ ≤ ‖x-y‖) ∧ f 0=0 ∧ (∀ x, 0 ≤ f x) ∧
      ‖T (position θ 0)‖^2=sourceNorm θ ξ ∧ T (position θ 0) ≠ 0 ∧
      SignedPhase.run (phaseSchedule gaps steps) grad (T (position θ 0))=(rq/a) • embedOld Yold ∧
      (∀ (i : Fin 8) (p : List ℝ), p.IsPrefix (gaps i) →
        grad (T (position θ i)-p.sum • (θ 15 • T (gradient θ i)))=θ 15 • T (gradient θ i)) ∧
      (∀ (i : Fin 8) (p : List ℝ), p.IsPrefix (gaps i) →
        SignedPhase.run (((List.ofFn (fun j => gaps j++[steps j])).take i.val).flatten++p)
          grad (T (position θ 0))=T (position θ i)-p.sum • (θ 15 • T (gradient θ i))) ∧
      (∀ (i : Fin 8) (p : List ℝ), p.IsPrefix (gaps i) →
        let X := T (position θ 0)
        let G := θ 15 • T (gradient θ i)
        let w := T (position θ i)-G-p.sum • G
        0 ≤ Inner.inner ℝ X w ∧ 0 ≤ Inner.inner ℝ X G ∧
        Inner.inner ℝ X G ≤ 11*θ 15*‖X‖^2/(10*H1 θ) ∧
        (3*θ 15/(7*H1 θ))*Inner.inner ℝ X w ≤ ψ w) ∧
      (∀ j, ψ (embedOld (z j))=d j ∧
        grad (embedOld (z j)+embedOld (g j))=embedOld (g j) ∧
        f (embedOld (z j)+embedOld (g j))=d j+‖g j‖^2/2) ∧
      (∀ v : E, Inner.inner ℝ (T (position θ 0)) (embedOld v)=0) := by
  obtain ⟨T,hr,hTY,hT,hend,hsh,hold,horth⟩ := aligned_signed_suffix_supports θ ξ ε ν β η
    hp hf ha hshift hμ.le hβ hmax hη hν hηb Yold hY n z g d hd hc hi hgz hzz hheight hgslope
  let rows := mergedRows θ T n z g d
  let P := Moreau.planeEpigraph rows hr
  have hnorm : ‖T (position θ 0)‖^2=sourceNorm θ ξ := by rw [← real_inner_self_eq_norm_sq,hT]; rfl
  have hnonzero : T (position θ 0) ≠ 0 := by
    intro hz
    have hn : 0 < sourceNorm θ ξ := source_norm_positive θ ξ hf.2.1 hf.2.2.1
    rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hnorm
    linarith
  have ht := eight_phase_trajectory θ T P gaps steps η a
    (fun i => θ 15*HighNeighborhood.inner ξ (gradient θ i) (shifted θ η i))
    (fun i => θ 15*HighNeighborhood.inner ξ (gradient θ i) (endpoint θ i 1))
    hμ (ne_of_gt hp.2.1) ha0 hgap hneg hphase hfinal hsh (fun i => hend i 1)
  rw [hTY] at ht
  refine ⟨T,hr,Moreau.planeMaximum_continuous rows,Moreau.planeMaximum_convex rows,
    Moreau.planeMaximum_zero rows hr,Moreau.planeMaximum_nonnegative rows,
    Moreau.envelope_convex P,Moreau.envelope_hasGradientAt P,Moreau.gradient_lipschitz P,
    Moreau.envelope_zero P,Moreau.envelope_nonnegative P,hnorm,hnonzero,ht.1,ht.2.1,ht.2.2,?_,?_,horth⟩
  · intro i p hprefix
    exact signed_phase_interface θ ξ T hT rows hr hp hf η hshift hμ i (gaps i)
      (hgap i) (hneg i) (hsh i) (hend i 1) p hprefix
  · intro j
    refine ⟨Moreau.plane_value_of_supports rows hr _ _ _ (hold j),?_⟩
    have h := Moreau.envelope_interpolates P (embedOld (z j)) (embedOld (g j)) (d j) (hold j)
    have hn : ‖(embedOld (g j) : Extended E)‖^2=‖g j‖^2 := by
      rw [← real_inner_self_eq_norm_sq,embedOld_inner,real_inner_self_eq_norm_sq]
    simpa only [hn] using h

end
end SilverAudit.HighInterpolation
