-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighPhysical

namespace SilverAudit.HighInterpolation
open HighParameters HighAffine HighNeighborhood GramRealization SignedIntervals Trajectory
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 800000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def determinant1 (θ : Param) : ℝ := θ 1*(θ 1+θ 2+θ 3)/(θ 3*θ 2)
def determinant2 (θ : Param) : ℝ := θ 4*(θ 4+θ 5+θ 6)/(θ 6*θ 5)

def gainWeight (i : Fin 7) : ℝ :=
  if i=0 then -(196+197*Real.sqrt 2)/256
  else if i.val<3 then (12+7*Real.sqrt 2)/64 else (17+3*Real.sqrt 2)/32

theorem gainWeight_eq (i : Fin 7) :
    (HighVariation.publishedVariation (HighVariation.gammaRow i)).real=gainWeight i := by
  fin_cases i <;> norm_num [HighVariation.publishedVariation,HighVariation.gammaRow,gainWeight,Q2.real] <;> ring

theorem Witness.smooth (θ : Param) (ξ : Coordinates) (n : ℕ) (D : Data E n)
    (a₂ : ℝ) (gaps : Fin 8 → List ℝ) (steps : Fin 8 → ℝ) (W : Witness θ ξ n D a₂ gaps steps) :
    let ψ := Moreau.planeMaximum W.rows
    let P := Moreau.planeEpigraph W.rows W.offsets
    Continuous ψ ∧ ConvexOn ℝ Set.univ ψ ∧ ψ 0=0 ∧ (∀ x, 0 ≤ ψ x) ∧
    ConvexOn ℝ Set.univ (Moreau.envelope P) ∧
    (∀ x, HasGradientAt (Moreau.envelope P) (Moreau.gradient P x) x) ∧
    (∀ x y, ‖Moreau.gradient P x-Moreau.gradient P y‖ ≤ ‖x-y‖) ∧
    Moreau.envelope P 0=0 ∧ (∀ x, 0 ≤ Moreau.envelope P x) :=
  ⟨Moreau.planeMaximum_continuous _,Moreau.planeMaximum_convex _,
    Moreau.planeMaximum_zero _ W.offsets,Moreau.planeMaximum_nonnegative _,
    Moreau.envelope_convex _,Moreau.envelope_hasGradientAt _,Moreau.gradient_lipschitz _,
    Moreau.envelope_zero _,Moreau.envelope_nonnegative _⟩

theorem Witness.score (θ : Param) (ξ : Coordinates) (n : ℕ) (D : Data E n)
    (a₂ : ℝ) (gaps : Fin 8 → List ℝ) (steps : Fin 8 → ℝ) (W : Witness θ ξ n D a₂ gaps steps)
    (ha₂ : a₂ ≠ 0) (hX : D.x 0 ≠ 0) :
    Real.log (‖D.x 0‖^2*θ 0^2*a₂^2*determinant1 θ*determinant2 θ/‖W.source‖^2)=
      Real.log (target θ/sourceNorm θ ξ) := by
  have hq := rq_positive.ne'
  have hx : ‖D.x 0‖ ≠ 0 := norm_ne_zero_iff.mpr hX
  have hs : sourceNorm θ ξ ≠ 0 := by
    intro hz
    have h := W.source_norm
    rw [hz,mul_zero] at h
    have : ‖W.source‖=0 := (sq_eq_zero_iff).mp h
    exact W.nonzero (norm_eq_zero.mp this)
  congr 1
  rw [W.source_norm]
  change ‖D.x 0‖^2*θ 0^2*a₂^2*determinant1 θ*determinant2 θ /
    ((a₂*‖D.x 0‖/rq)^2*sourceNorm θ ξ)=rq^2*θ 0^2*determinant1 θ*determinant2 θ/sourceNorm θ ξ
  field_simp

def totalNegative (gaps : Fin 8 → List ℝ) : ℝ := ∑ i, negativeMass (gaps i)

theorem phase_clock_from_pivot (θ : Param) (i : Fin 7) (h : List ℝ) (step : ℝ)
    (hm : gap θ i.castSucc=θ 15*(1+prefixMax h))
    (hb : pivot θ i=θ 15*(step-1-drawdown h)) :
    phase θ i=θ 15*(h.sum+step) := by
  rw [phase,hm,hb]
  unfold drawdown
  ring

theorem final_clock_from_pivot (θ : Param) (a₂ : ℝ) (h : List ℝ) (step : ℝ)
    (hm : gap θ 7=θ 15*(1+prefixMax h))
    (hb : θ 5/a₂=θ 15*(step-1-drawdown h)) :
    gap θ 7+θ 5/a₂=θ 15*(h.sum+step) := by
  rw [hm,hb]
  unfold drawdown
  ring

theorem totalNegative_nonnegative (gaps : Fin 8 → List ℝ) : 0 ≤ totalNegative gaps :=
  Finset.sum_nonneg (fun i _ => SignedPhase.negativeMass_nonnegative (gaps i))

theorem negativeMass_le_total (gaps : Fin 8 → List ℝ) (i : Fin 8) :
    negativeMass (gaps i) ≤ totalNegative gaps :=
  Finset.single_le_sum (fun j _ => SignedPhase.negativeMass_nonnegative (gaps j)) (Finset.mem_univ i)

/-- The eight-phase lemma: universal constants precede the clocks, arbitrary
signed gap schedules, suffix data, and all 128 actual smooth convex functions. -/
theorem high_lemma : ∃ κ > 0, ∃ δ > 0, ∃ ε > 0, ∃ cneg > 0, ∃ cstar > 0,
    ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (θ : Param), (∀ i, |θ i-HighParameters.reference i| ≤ δ) →
    ∀ (a₂ H₃ : ℝ), 0 < θ 15 → 0 < a₂ → 0 < H₃ →
    θ 15*a₂*H₃/H2 θ ≤ rq+ε →
    ∀ (n : ℕ) (D : Data E n), D.x 0 ≠ 0 → SourceBounds D H₃ →
    ∀ (gaps : Fin 8 → List ℝ) (steps : Fin 8 → ℝ),
    (∀ i, gap θ i=θ 15*(1+prefixMax (gaps i))) →
    (∀ i : Fin 7, phase θ i=θ 15*((gaps i.castSucc).sum+steps i.castSucc)) →
    gap θ 7+θ 5/a₂=θ 15*((gaps 7).sum+steps 7) →
    θ 15*totalNegative gaps ≤ cneg*(θ 15*a₂*H₃/H2 θ) →
    ∃ family : ∀ σ : Sign, Witness θ (solution (signSeed κ σ) θ) n D a₂ gaps steps,
      let σ := selectSign (HighClockMap.gainOf θ)
      (∑ i : Fin 7, gainWeight i/HighAffine.D.real*HighClockMap.gainOf θ i)+
        cstar*(∑ i : Fin 7, |HighClockMap.gainOf θ i|) ≤
      Real.log (‖D.x 0‖^2*θ 0^2*a₂^2*determinant1 θ*determinant2 θ/‖(family σ).source‖^2) := by
  obtain ⟨κ,hκ,r,hr,ε,hε,ν,hν,hfam⟩ := uniform_signed_finite_family
  refine ⟨κ,hκ,r/2,by positivity,ε,hε,ν,hν,κ/(2*HighAffine.D.real),
    div_pos hκ (mul_pos (by norm_num) D_positive),?_⟩
  intro E _ _ _ θ hθ a₂ H₃ hμ ha₂ hH₃ hβmax n D hX hb gaps steps hgap hphase hfinal hneg
  have hdist : dist θ HighParameters.reference < r := by
    apply (dist_pi_lt_iff hr).mpr
    intro i
    rw [Real.dist_eq]
    exact (hθ i).trans_lt (by linarith)
  have h := hfam θ hdist
  let η := θ 15*totalNegative gaps
  have hη : 0 ≤ η := mul_nonneg hμ.le (totalNegative_nonnegative gaps)
  have hηmax : η ≤ ν*(rq+ε) := hneg.trans (mul_le_mul_of_nonneg_left hβmax hν.le)
  have hex (σ : Sign) : Nonempty (Witness θ (solution (signSeed κ σ) θ) n D a₂ gaps steps) :=
    physical_signed_witness θ _ ε ν η a₂ H₃ (h.1 σ).1 (h.1 σ).2.1 (h.1 σ).2.2.1
      ((h.1 σ).2.2.2 η hη hηmax) hμ ha₂ hH₃ hβmax hη hν.le hneg n D hX hb
      gaps steps hgap (fun i => mul_le_mul_of_nonneg_left (negativeMass_le_total gaps i) hμ.le)
      hphase hfinal
  let family := fun σ => Classical.choice (hex σ)
  refine ⟨family,?_⟩
  dsimp only
  rw [(family (selectSign (HighClockMap.gainOf θ))).score θ _ n D a₂ gaps steps ha₂.ne' hX]
  simpa only [logScore,gainWeight_eq] using h.2

end
end SilverAudit.HighInterpolation
