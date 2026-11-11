-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.PruningMaximum

namespace SilverAudit.Transport
open Bands
noncomputable section
set_option maxHeartbeats 5000000

theorem bellmanValue_reward_mono (T : ScheduleTree) (U : Finset (List Bool))
    (reward reward' : List Bool → ℝ) (h : ∀ p,reward p ≤ reward' p) (path : List Bool) :
    bellmanValue T U reward path ≤ bellmanValue T U reward' path := by
  induction T generalizing path with
  | leaf xs => exact le_rfl
  | node left q right ihL ihR =>
    by_cases hp : path ∈ U
    · rw [bellmanValue,bellmanValue,if_pos hp,if_pos hp]
      apply max_le_max le_rfl
      linarith only [h path,ihL (path++[false]),ihR (path++[true])]
    · simp only [bellmanValue,if_neg hp,le_refl]

theorem actualValue_penalty_antitone (T : ScheduleTree) (U : Finset (List Bool)) (B Λ penalty penalty' : ℝ)
    (h : penalty ≤ penalty') (v : List Bool) :
    actualValue T U B Λ penalty' v ≤ actualValue T U B Λ penalty v := by
  apply bellmanValue_reward_mono
  intro p
  linarith only [h]

structure PruningConclusion (T : ScheduleTree) (U : Finset (List Bool)) (B Λ penalty : ℝ) : Prop where
  bounds : ∀ v : List Bool,0 ≤ actualValue T U B Λ penalty v ∧
    actualValue T U B Λ penalty v ≤ localRefinementBudget (T.descend v) B (terminalPathPadding v Λ)
  maximum : ∀ v : List Bool,
    (∀ A : Finset (List Bool),RootedAdmissible T U v A →
      (∑ p ∈ A,(T.splitGain p B Λ-penalty)) ≤ actualValue T U B Λ penalty v) ∧
    ∃ A : Finset (List Bool),RootedAdmissible T U v A ∧
      (∑ p ∈ A,(T.splitGain p B Λ-penalty))=actualValue T U B Λ penalty v
  monotone : ∀ U' : Finset (List Bool),U ⊆ U' → ∀ v : List Bool,
    actualValue T U B Λ penalty v ≤ actualValue T U' B Λ penalty v
  marked_bellman : (∑ p ∈ U,T.effectiveWeight B p*(T.splitGain p B Λ-penalty)) ≤
    (∑ p ∈ forestRoots U,T.effectiveWeight B p*actualValue T U B Λ penalty p)-
    ∑ e ∈ forestEdges U,(T.effectiveWeight B e.1-T.effectiveWeight B e.2)*actualValue T U B Λ penalty e.2

/-- Source Lemma pruning, with one uniform threshold before every actual
tree, terminal padding, arbitrary eligible set and root. Any sufficiently
large fixed eta works. The value is the literal attained finite maximum. -/
theorem pruning_lemma (c1 : ℝ) (hc1 : 0<c1) :
    ∃ eta0 u0 : ℝ,0<eta0 ∧ 1 ≤ u0 ∧ ∀ eta : ℝ,eta0 ≤ eta →
      ∀ u : ℝ,u0 ≤ u → ∀ (T : ScheduleTree) (Λ : ℝ),0 ≤ Λ →
      ∀ U : Finset (List Bool),(∀ p ∈ U,Real.exp (c1*u)<T.vertexValue p) →
      PruningConclusion T U (Real.exp (c1*u)) Λ (eta/u) := by
  obtain ⟨eta0,u0,heta0,hu0,huniform⟩ := uniform_pruning_value_bound c1 hc1
  refine ⟨eta0,u0,heta0,hu0,?_⟩
  intro eta heta u hu T Λ hΛ U helig
  have hupos : 0<u := lt_of_lt_of_le (by norm_num) (hu0.trans hu)
  refine {
    bounds := ?_
    maximum := actualValue_is_maximum T U _ Λ _
    monotone := fun U' hU' v => actualValue_mono T U U' _ Λ _ hU' v
    marked_bellman := actual_marked_bellman T U _ Λ _ (Real.exp_pos _).le helig
  }
  intro v
  refine ⟨actualValue_nonneg T U _ Λ _ v,?_⟩
  exact (actualValue_penalty_antitone T U _ Λ (eta0/u) (eta/u)
    (div_le_div_of_nonneg_right heta hupos.le) v).trans (huniform u hu T Λ hΛ U helig v).2

end
end SilverAudit.Transport
