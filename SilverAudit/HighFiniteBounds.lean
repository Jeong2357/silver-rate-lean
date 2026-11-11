-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighFiniteFamily

namespace SilverAudit.HighNeighborhood
open HighParameters HighAffine Matrix
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0

def ParametersPositive (θ : Param) : Prop :=
  0 < θ 0 ∧ 0 < θ 5 ∧ 0 < H1 θ ∧ 0 < H2 θ ∧
    (∀ i, 0 < gap θ i) ∧ (∀ i, 0 < pivot θ i)

theorem rq_positive : 0 < rq := by
  rw [rq, HighVariation.real_q]
  exact ClockSplit.q_positive

theorem reference_parameters_positive : ParametersPositive HighParameters.reference := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change (0 : ℝ) < 1; norm_num
  · change (0 : ℝ) < 1; norm_num
  · rw [H1_reference, Q2.real_s]; positivity
  · rw [H2_reference, Q2.real_s]; positivity
  · intro i; rw [gap_reference]; exact rq_positive
  · intro i
    have hq := rq_positive
    fin_cases i
    · change 0 < rq*rq; positivity
    · exact hq
    · change 0 < rq*rq; positivity
    · change (0 : ℝ) < 1/1; norm_num
    · change 0 < rq*rq; positivity
    · exact hq
    · change 0 < rq*rq; positivity

theorem eventually_parameters_positive : ∀ᶠ θ in nhds HighParameters.reference, ParametersPositive θ := by
  have h0 := (continuous_apply 0 : Continuous (fun θ : Param => θ 0)).continuousAt.tendsto.eventually
    (isOpen_Ioi.mem_nhds reference_parameters_positive.1)
  have h5 := (continuous_apply 5 : Continuous (fun θ : Param => θ 5)).continuousAt.tendsto.eventually
    (isOpen_Ioi.mem_nhds reference_parameters_positive.2.1)
  have c1 : Continuous H1 := by unfold H1; fun_prop
  have c2 : Continuous H2 := by unfold H2; fun_prop
  have h1 := c1.continuousAt.tendsto.eventually (isOpen_Ioi.mem_nhds reference_parameters_positive.2.2.1)
  have h2 := c2.continuousAt.tendsto.eventually (isOpen_Ioi.mem_nhds reference_parameters_positive.2.2.2.1)
  have hg : ∀ᶠ θ in nhds HighParameters.reference, ∀ i, 0 < gap θ i := by
    apply Filter.eventually_all.mpr
    intro i
    exact (analytic_gap HighParameters.reference i).continuousAt.tendsto.eventually
      (isOpen_Ioi.mem_nhds (reference_parameters_positive.2.2.2.2.1 i))
  have hp : ∀ᶠ θ in nhds HighParameters.reference, ∀ i, 0 < pivot θ i := by
    apply Filter.eventually_all.mpr
    intro i
    exact (analytic_pivot HighParameters.reference reference_regular.1 i).continuousAt.tendsto.eventually
      (isOpen_Ioi.mem_nhds (reference_parameters_positive.2.2.2.2.2 i))
  filter_upwards [h0,h5,h1,h2,hg,hp] with θ h0 h5 h1 h2 hg hp
  exact ⟨h0,h5,h1,h2,hg,hp⟩

theorem source_nonzero (θ : Param) (ξ : Coordinates) (hs : StrictGood θ ξ) : position θ 0 ≠ 0 := by
  intro hz
  have hp := hs (.inl (0,2))
  change 0 < inner ξ (position θ 0) (gradient θ 0) at hp
  rw [hz, inner_comm, inner_zero_right] at hp
  exact (lt_irrefl _ hp)

theorem source_norm_positive (θ : Param) (ξ : Coordinates)
    (hg : (gramOf ξ).PosDef) (hs : StrictGood θ ξ) : 0 < inner ξ (position θ 0) (position θ 0) := by
  have h := hg.dotProduct_mulVec_pos (source_nonzero θ ξ hs)
  simpa only [inner, dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, mul_assoc] using h

theorem slope_bounds (θ : Param) (ξ : Coordinates) (hp : ParametersPositive θ) (hs : StrictGood θ ξ)
    (i : Fin 7) :
    -1 ≤ H2 θ * inner ξ Y (gradient θ i.castSucc) ∧
    H2 θ * inner ξ Y (gradient θ i.castSucc) ≤ 3/7 ∧
    0 ≤ inner ξ (position θ 0) (gradient θ i.castSucc) ∧
    inner ξ (position θ 0) (gradient θ i.castSucc) ≤
      11 * inner ξ (position θ 0) (position θ 0) / (10*H1 θ) := by
  have h0 := hs (.inl (i,0))
  have h1 := hs (.inl (i,1))
  have h2 := hs (.inl (i,2))
  have h3 := hs (.inl (i,3))
  change 0 < inner ξ Y (gradient θ i.castSucc) + 1/H2 θ at h0
  change 0 < 3/(7*H2 θ) - inner ξ Y (gradient θ i.castSucc) at h1
  change 0 < inner ξ (position θ 0) (gradient θ i.castSucc) at h2
  change 0 < 11 * inner ξ (position θ 0) (position θ 0) / (10*H1 θ) -
    inner ξ (position θ 0) (gradient θ i.castSucc) at h3
  have hH := hp.2.2.2.1
  refine ⟨?_,?_,h2.le,by linarith⟩
  · have hm := mul_pos hH h0
    have hn : H2 θ ≠ 0 := ne_of_gt hH
    field_simp at hm
    nlinarith
  · have hm := mul_pos hH h1
    have hn : H2 θ ≠ 0 := ne_of_gt hH
    field_simp at hm
    nlinarith

/-- An actual parameter ball where all finite feasibility requirements hold,
including positive clock parameters and a nonzero source. -/
theorem uniform_positive_finite_family : ∃ κ > 0, ∃ δ > 0, ∀ σ : Sign,
    (∀ i : Fin 7, HasDerivAt (HighVariation.lagrangianPath (HighVariation.gammaRow i) (signSeed κ σ))
      ((HighVariation.publishedVariation (HighVariation.gammaRow i)).real + κ * signValue σ i) 0) ∧
    (∀ θ, dist θ HighParameters.reference < δ →
      ParametersPositive θ ∧ FiniteConditions θ (solution (signSeed κ σ) θ) ∧
      0 < inner (solution (signSeed κ σ) θ) (position θ 0) (position θ 0) ∧
      ∀ k, AnalyticAt ℝ (fun t => solution (signSeed κ σ) t k) θ) := by
  obtain ⟨κ,hκ,δ,hδ,hfam⟩ := uniform_finite_family
  obtain ⟨ε,hε,hpos⟩ := Metric.eventually_nhds_iff.mp eventually_parameters_positive
  refine ⟨κ,hκ,min δ ε,lt_min hδ hε,fun σ => ⟨(hfam σ).2.1,?_⟩⟩
  intro θ hθ
  obtain ⟨hc,han⟩ := (hfam σ).2.2 θ (lt_of_lt_of_le hθ (min_le_left _ _))
  exact ⟨hpos (lt_of_lt_of_le hθ (min_le_right _ _)),hc,
    source_norm_positive θ _ hc.2.1 hc.2.2.1,han⟩

/-- The same result in the paper's coordinatewise closed-box convention. -/
theorem uniform_box_finite_family : ∃ κ > 0, ∃ δ > 0, ∀ σ : Sign,
    (∀ i : Fin 7, HasDerivAt (HighVariation.lagrangianPath (HighVariation.gammaRow i) (signSeed κ σ))
      ((HighVariation.publishedVariation (HighVariation.gammaRow i)).real + κ * signValue σ i) 0) ∧
    (∀ θ, (∀ a, |θ a-HighParameters.reference a| ≤ δ) →
      ParametersPositive θ ∧ FiniteConditions θ (solution (signSeed κ σ) θ) ∧
      0 < inner (solution (signSeed κ σ) θ) (position θ 0) (position θ 0) ∧
      ∀ k, AnalyticAt ℝ (fun t => solution (signSeed κ σ) t k) θ) := by
  obtain ⟨κ,hκ,δ,hδ,hfam⟩ := uniform_positive_finite_family
  refine ⟨κ,hκ,δ/2,by positivity,fun σ => ⟨(hfam σ).1,?_⟩⟩
  intro θ hθ
  apply (hfam σ).2 θ
  apply (dist_pi_lt_iff hδ).mpr
  intro a
  rw [Real.dist_eq]
  exact (hθ a).trans_lt (by linarith)

def selectSign (γ : Fin 7 → ℝ) : Sign := fun i => decide (0 ≤ γ i)

theorem selected_sign_matches_absolute (γ : Fin 7 → ℝ) (i : Fin 7) :
    signValue (selectSign γ) i * γ i = |γ i| := by
  by_cases h : 0 ≤ γ i
  · simp [selectSign,signValue,h,abs_of_nonneg h]
  · simp [selectSign,signValue,h,abs_of_neg (lt_of_not_ge h)]

end
end SilverAudit.HighNeighborhood
