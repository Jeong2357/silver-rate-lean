-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighStructural

namespace SilverAudit.HighNeighborhood
open HighParameters HighAffine Matrix
noncomputable section
set_option maxHeartbeats 0

def sourceSlope (θ : Param) (ξ : Coordinates) : ℝ := inner ξ Y (gradient θ 0)

theorem reference_sourceSlope : 0 < sourceSlope HighParameters.reference reference := by
  unfold sourceSlope
  rw [gradient_reference_vector, inner_Y_reference]
  exact Q2.real_pos_of_lower_pos _ (by decide +kernel)

theorem continuousAt_sourceSlope (p : Param × Coordinates) (h5 : p.1 5 ≠ 0) :
    ContinuousAt (fun z => sourceSlope z.1 z.2) p := by
  exact continuousAt_inner continuousAt_snd (fun _ => continuousAt_const)
    (continuousAt_gradient_joint p h5 0)

theorem eventually_sourceSlope (p : Param × Coordinates) (h5 : p.1 5 ≠ 0)
    (hp : 0 < sourceSlope p.1 p.2) : ∀ᶠ z in nhds p, 0 < sourceSlope z.1 z.2 :=
  (continuousAt_sourceSlope p h5).tendsto.eventually (isOpen_Ioi.mem_nhds hp)

theorem positive_common_feasible_perturbation : ∃ κ > 0, ∀ σ : Sign,
    GramGood (signSeed κ σ) ∧ StrictGood HighParameters.reference (signSeed κ σ) ∧
      0 < sourceSlope HighParameters.reference (signSeed κ σ) := by
  have hextra : ∀ᶠ κ in nhds (0 : ℝ), ∀ σ : Sign,
      0 < sourceSlope HighParameters.reference (signSeed κ σ) := by
    apply Filter.eventually_all.mpr
    intro σ
    have hc : ContinuousAt (fun κ => (HighParameters.reference, signSeed κ σ)) (0 : ℝ) :=
      continuousAt_const.prodMk (continuous_signSeed σ).continuousAt
    have ht : Filter.Tendsto (fun κ => (HighParameters.reference, signSeed κ σ)) (nhds (0 : ℝ))
        (nhds (HighParameters.reference,reference)) := by
      simpa only [signSeed_zero] using hc.tendsto
    exact ht.eventually (eventually_sourceSlope _ reference_regular.2.1 reference_sourceSlope)
  have hall : ∀ᶠ κ in nhds (0 : ℝ), ∀ σ : Sign,
      GramGood (signSeed κ σ) ∧ StrictGood HighParameters.reference (signSeed κ σ) ∧
        0 < sourceSlope HighParameters.reference (signSeed κ σ) := by
    filter_upwards [eventually_all_sign_seeds,hextra] with κ h h'
    exact fun σ => ⟨(h σ).1,(h σ).2,h' σ⟩
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨ε/2,by positivity,he ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < ε/2)]
  linarith

def FiniteConditions (θ : Param) (ξ : Coordinates) : Prop :=
  AffineConditions θ ξ ∧ (gramOf ξ).PosDef ∧ StrictGood θ ξ ∧ 0 < sourceSlope θ ξ ∧
  (0 ≤ θ 15 → (∀ i e j, 0 ≤ endpointResidual θ ξ i e j) ∧
    (∀ i e, 0 ≤ suffixResidual θ ξ i e))

theorem eventually_finite_solution (seed : Coordinates) (hseed : realA *ᵥ seed = rhs)
    (hg : GramGood seed) (hs : StrictGood HighParameters.reference seed)
    (hy : 0 < sourceSlope HighParameters.reference seed) :
    ∀ᶠ θ in nhds HighParameters.reference,
      FiniteConditions θ (solution seed θ) ∧ ∀ k, AnalyticAt ℝ (fun t => solution seed t k) θ := by
  have hcont : Filter.Tendsto (solution seed) (nhds HighParameters.reference) (nhds seed) := by
    simpa only [solution_reference seed hseed] using (continuous_solution_reference seed).tendsto
  have hp : Filter.Tendsto (fun θ => (θ,solution seed θ)) (nhds HighParameters.reference)
      (nhds (HighParameters.reference,seed)) := by
    simpa only [nhds_prod_eq,id_eq] using continuousAt_id.tendsto.prodMk hcont
  have he := hp.eventually (eventually_sourceSlope _ reference_regular.2.1 hy)
  filter_upwards [eventually_solution_properties seed hseed hg hs,he] with θ h hY
  have ha := coefficients_imply_constraints θ (solution seed θ) h.1
  refine ⟨⟨ha,GramGood_posDef _ h.2.1,h.2.2.1,hY,?_⟩,h.2.2.2⟩
  intro hμ
  exact ⟨all_endpoint_nonnegative θ _ ha h.2.2.1 hμ hY.le,
    all_suffix_nonnegative θ _ ha h.2.2.1⟩

/-- The paper's finite Gram/plane feasibility system has one analytic branch per sign,
with a single perturbation size and parameter radius for all 128 branches. -/
theorem uniform_finite_family : ∃ κ > 0, ∃ δ > 0, ∀ σ : Sign,
    realA *ᵥ signSeed κ σ = rhs ∧
    (∀ i : Fin 7, HasDerivAt (HighVariation.lagrangianPath (HighVariation.gammaRow i) (signSeed κ σ))
      ((HighVariation.publishedVariation (HighVariation.gammaRow i)).real + κ * signValue σ i) 0) ∧
    (∀ θ, dist θ HighParameters.reference < δ →
      FiniteConditions θ (solution (signSeed κ σ) θ) ∧
      ∀ k, AnalyticAt ℝ (fun t => solution (signSeed κ σ) t k) θ) := by
  obtain ⟨κ,hκ,hseeds⟩ := positive_common_feasible_perturbation
  have hall : ∀ᶠ θ in nhds HighParameters.reference, ∀ σ : Sign,
      FiniteConditions θ (solution (signSeed κ σ) θ) ∧
      ∀ k, AnalyticAt ℝ (fun t => solution (signSeed κ σ) t k) θ := by
    apply Filter.eventually_all.mpr
    intro σ
    exact eventually_finite_solution _ (perturb_feasible _) (hseeds σ).1 (hseeds σ).2.1 (hseeds σ).2.2
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hall
  exact ⟨κ,hκ,δ,hδ,fun σ => ⟨perturb_feasible _,
    fun i => perturb_derivative (fun i => κ*signValue σ i) i,fun _ hθ => hd hθ σ⟩⟩

end
end SilverAudit.HighNeighborhood
