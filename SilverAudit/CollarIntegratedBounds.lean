-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ActualCollarGeometry

namespace SilverAudit.Transport
open Bands MeasureTheory Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 7500000

/-- The sum of all boundary budgets, with no dependence on the number of
collars. Actual pruning values are paid by distinct source shadows. -/
theorem collar_boundary_budget_sum : ∃ δ : ℝ,0<δ ∧ ∀ (xs : List ℝ) (V Bad : Finset (List Bool))
    (U : ℕ → Finset (List Bool)) (I : Finset ℕ) (B Λ η penalty l r A : ℝ),
    let T := cartesianTree xs
    2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → l ≤ r →
    CollarGeometry T V Bad U B Λ η →
    (∀ v ∈ V,Real.log (T.vertexValue v-B) ∈ Icc l r) →
    (∀ j ∈ I,PruningConclusion T (U j) B Λ penalty) →
    (∫ y in l+Real.log Silver.rho/4..r+Real.log Silver.rho/2,
      Real.exp (Silver.nu*y)*effectiveRefinementBudget xs.length (fun i => xs[i.val]) B Λ y) ≤ A →
    (∑ j ∈ I,collarBoundaryBudget T V Bad (U j) B Λ penalty) ≤
      A/shadowMass Silver.nu (Real.log Silver.rho/4) (Real.log Silver.rho/2) := by
  obtain ⟨δ,hδ,hcharge⟩ := frontier_refinement_shadow_charge
  refine ⟨δ,hδ,?_⟩
  intro xs V Bad U I B Λ η penalty l r A
  dsimp only
  intro hB hΛ hη hηδ hlr hgeometry hlog hpruning hbudget
  let T := cartesianTree xs
  let R := I.biUnion (fun j => regularCollarRoots V Bad (U j))
  have hdisj : Set.PairwiseDisjoint (↑I : Set ℕ) (fun j => regularCollarRoots V Bad (U j)) := by
    intro i hi j hj hij
    exact collar_roots_pairwise_disjoint V Bad U hgeometry.monotone hgeometry.subset hgeometry.join hij
  have hRV : R ⊆ V := by
    intro v hv
    obtain ⟨i,hi,hvi⟩ := Finset.mem_biUnion.mp hv
    exact hgeometry.subset i (Finset.mem_filter.mp (Finset.mem_filter.mp hvi).1).1
  have hgood : ∀ v ∈ R,∃ p : List Bool,∃ b : Bool,v=p++[b] ∧ T.IsGood p B Λ η ∧ T.IsGood v B Λ η := by
    intro v hv
    obtain ⟨i,hi,hvi⟩ := Finset.mem_biUnion.mp hv
    exact hgeometry.good i v hvi
  have hcharged := hcharge xs R B Λ η l r A hB hΛ hη hηδ hlr hgood
    (fun v hv => hlog v (hRV hv)) hbudget
  have hbound : (∑ j ∈ I,collarBoundaryBudget T V Bad (U j) B Λ penalty) ≤
      ∑ v ∈ R,T.effectiveWeight B v*T.frontierRefinementTerm v B Λ := by
    rw [Finset.sum_biUnion hdisj]
    apply Finset.sum_le_sum
    intro j hj
    apply Finset.sum_le_sum
    intro v hv
    exact mul_le_mul_of_nonneg_left ((hpruning j hj).bounds v).2 (T.effectiveWeight_nonneg B v)
  exact hbound.trans hcharged

end
end SilverAudit.Transport
