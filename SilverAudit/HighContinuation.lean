-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighAffineSolution
import SilverAudit.HighResidualContinuity

namespace SilverAudit.HighNeighborhood
open HighParameters HighAffine Matrix
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0

def LocalProperties (seed : Coordinates) (θ : Param) : Prop :=
  coefficients θ *ᵥ solution seed θ = rhs ∧ GramGood (solution seed θ) ∧
  StrictGood θ (solution seed θ) ∧ ∀ k, AnalyticAt ℝ (fun t => solution seed t k) θ

theorem eventually_solution_properties (seed : Coordinates) (hseed : realA *ᵥ seed = rhs)
    (hg : GramGood seed) (hs : StrictGood HighParameters.reference seed) :
    ∀ᶠ θ in nhds HighParameters.reference, LocalProperties seed θ := by
  have hcont : Filter.Tendsto (solution seed) (nhds HighParameters.reference) (nhds seed) := by
    simpa only [solution_reference seed hseed] using (continuous_solution_reference seed).tendsto
  have hp : Filter.Tendsto (fun θ => (θ, solution seed θ)) (nhds HighParameters.reference)
      (nhds (HighParameters.reference, seed)) := by
    simpa only [nhds_prod_eq, id_eq] using continuousAt_id.tendsto.prodMk hcont
  have hstrict := hp.eventually (eventually_StrictGood
    (HighParameters.reference,seed) reference_regular hs)
  have hgram := hcont.eventually (isOpen_GramGood.mem_nhds hg)
  filter_upwards [eventually_regular, eventually_minor_invertible,
    eventually_solution_satisfies seed, hstrict, hgram] with θ hr hd he hs' hg'
  exact ⟨he,hg',hs',analytic_solution seed θ hr.1 hr.2.1 hd⟩

theorem solution_neighborhood (seed : Coordinates) (hseed : realA *ᵥ seed = rhs)
    (hg : GramGood seed) (hs : StrictGood HighParameters.reference seed) :
    ∃ δ > 0, ∀ θ, dist θ HighParameters.reference < δ → LocalProperties seed θ := by
  exact Metric.eventually_nhds_iff.mp (eventually_solution_properties seed hseed hg hs)

def derivativeRightInverse : Matrix (Fin 43) (Fin 7) ℝ :=
  HighVariation.realTangent * HighVariation.realResponseInverse
def perturb (v : Fin 7 → ℝ) : Coordinates := reference + derivativeRightInverse *ᵥ v

theorem rightInverse_kernel : realA * derivativeRightInverse = 0 := by
  rw [derivativeRightInverse, ← Matrix.mul_assoc, HighVariation.tangent_in_kernel, Matrix.zero_mul]

theorem rightInverse_response : HighVariation.realLinearized * derivativeRightInverse = 1 := by
  rw [derivativeRightInverse, ← Matrix.mul_assoc, HighVariation.tangent_response,
    HighVariation.response_mul_inverse]

theorem perturb_feasible (v : Fin 7 → ℝ) : realA *ᵥ perturb v = rhs := by
  rw [perturb, Matrix.mulVec_add, Matrix.mulVec_mulVec, rightInverse_kernel, Matrix.zero_mulVec,
    add_zero]
  exact HighVariation.reference_affine_feasible

theorem perturb_derivative (v : Fin 7 → ℝ) (i : Fin 7) :
    HasDerivAt (HighVariation.lagrangianPath (HighVariation.gammaRow i) (perturb v))
      ((HighVariation.publishedVariation (HighVariation.gammaRow i)).real + v i) 0 := by
  have hv : HighVariation.realLinearized *ᵥ (derivativeRightInverse *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, rightInverse_response, Matrix.one_mulVec]
  have hi := congrFun hv i
  change (∑ k, (HighVariation.linearized (HighVariation.gammaRow i) k).real *
    (derivativeRightInverse *ᵥ v) k) = v i at hi
  have hb := HighVariation.real_reference_variation (HighVariation.gammaRow i)
  convert! HighVariation.lagrangianPath_hasDerivAt (HighVariation.gammaRow i) (perturb v) using 1
  simp only [HighVariation.linearAction, perturb, Pi.add_apply, reference,
    mul_add, Finset.sum_add_distrib]
  linarith

theorem continuous_perturb : Continuous perturb := by
  exact continuous_const.add (continuous_const.matrix_mulVec continuous_id)

theorem perturb_zero : perturb 0 = reference := by simp [perturb]

abbrev Sign := Fin 7 → Bool
def signValue (σ : Sign) (i : Fin 7) : ℝ := if σ i then 1 else -1
def signSeed (κ : ℝ) (σ : Sign) : Coordinates := perturb (fun i => κ * signValue σ i)

theorem sign_card : Fintype.card Sign = 128 := by decide +kernel

theorem signSeed_zero (σ : Sign) : signSeed 0 σ = reference := by
  simp only [signSeed, zero_mul]
  exact perturb_zero

theorem continuous_signSeed (σ : Sign) : Continuous (fun κ => signSeed κ σ) := by
  apply continuous_perturb.comp
  exact continuous_pi (fun i => continuous_id.mul continuous_const)

theorem eventually_all_sign_seeds :
    ∀ᶠ κ in nhds (0 : ℝ), ∀ σ : Sign,
      GramGood (signSeed κ σ) ∧ StrictGood HighParameters.reference (signSeed κ σ) := by
  apply Filter.eventually_all.mpr
  intro σ
  have hcont : Filter.Tendsto (fun κ => signSeed κ σ) (nhds (0 : ℝ)) (nhds reference) := by
    have hc : ContinuousAt (fun κ => signSeed κ σ) (0 : ℝ) := (continuous_signSeed σ).continuousAt
    simpa only [signSeed_zero] using hc.tendsto
  have hpair : Filter.Tendsto (fun κ => (HighParameters.reference, signSeed κ σ)) (nhds (0 : ℝ))
      (nhds (HighParameters.reference, reference)) := by
    simpa only [nhds_prod_eq] using
      (tendsto_const_nhds (x := HighParameters.reference)).prodMk hcont
  exact (hcont.eventually eventually_GramGood).and
    (hpair.eventually (eventually_StrictGood (HighParameters.reference,reference)
      reference_regular reference_StrictGood))

theorem positive_common_perturbation : ∃ κ > 0, ∀ σ : Sign,
    GramGood (signSeed κ σ) ∧ StrictGood HighParameters.reference (signSeed κ σ) := by
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp eventually_all_sign_seeds
  refine ⟨ε/2, by positivity, h ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < ε/2)]
  linarith

/-- The same positive perturbation and parameter radius work for all 128 sign choices. -/
theorem uniform_analytic_family : ∃ κ > 0, ∃ δ > 0, ∀ σ : Sign,
    realA *ᵥ signSeed κ σ = rhs ∧
    (∀ i : Fin 7, HasDerivAt (HighVariation.lagrangianPath (HighVariation.gammaRow i) (signSeed κ σ))
      ((HighVariation.publishedVariation (HighVariation.gammaRow i)).real + κ * signValue σ i) 0) ∧
    (∀ θ, dist θ HighParameters.reference < δ →
      coefficients θ *ᵥ solution (signSeed κ σ) θ = rhs ∧
      (gramOf (solution (signSeed κ σ) θ)).PosDef ∧
      StrictGood θ (solution (signSeed κ σ) θ) ∧
      ∀ k, AnalyticAt ℝ (fun t => solution (signSeed κ σ) t k) θ) := by
  obtain ⟨κ,hκ,hseed⟩ := positive_common_perturbation
  have hall : ∀ᶠ θ in nhds HighParameters.reference, ∀ σ : Sign, LocalProperties (signSeed κ σ) θ := by
    apply Filter.eventually_all.mpr
    intro σ
    exact eventually_solution_properties _ (perturb_feasible _) (hseed σ).1 (hseed σ).2
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨κ,hκ,δ,hδ,fun σ => ⟨perturb_feasible _, ?_, ?_⟩⟩
  · exact fun i => perturb_derivative (fun i => κ * signValue σ i) i
  · intro θ hθ
    obtain ⟨ha,hg,hs,han⟩ := hd hθ σ
    exact ⟨ha,GramGood_posDef _ hg,hs,han⟩

end
end SilverAudit.HighNeighborhood
