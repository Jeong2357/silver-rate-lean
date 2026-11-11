-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.FrontierRefinementCharge

namespace SilverAudit.Transport
open Bands
open scoped Classical
noncomputable section
set_option maxHeartbeats 7500000

def collarBoundaryBudget (T : ScheduleTree) (V Bad U : Finset (List Bool)) (B Λ penalty : ℝ) : ℝ :=
  ∑ v ∈ regularCollarRoots V Bad U,T.effectiveWeight B v*actualValue T U B Λ penalty v

theorem collarBoundaryBudget_nonneg (T : ScheduleTree) (V Bad U : Finset (List Bool)) (B Λ penalty : ℝ) :
    0 ≤ collarBoundaryBudget T V Bad U B Λ penalty :=
  Finset.sum_nonneg (fun v hv => mul_nonneg (T.effectiveWeight_nonneg B v) (actualValue_nonneg T U B Λ penalty v))

theorem parent_effectiveWeight_le (T : ScheduleTree) (hT : T.Cartesian) (B : ℝ) (hB : 0 ≤ B)
    (v : List Bool) (hne : v ≠ []) : T.effectiveWeight B v ≤ T.effectiveWeight B v.dropLast := by
  have heq := List.dropLast_append_getLast hne
  have hh := T.child_weight_le hT B hB v.dropLast (v.getLast hne)
  rwa [heq] at hh

/-- The exact discrete collar Bellman estimate before inserting the uniform
endpoint and volume budgets. Old boundaries pay distinct internal losses. -/
theorem actual_collar_bellman (T : ScheduleTree) (hT : T.Cartesian) (V Bad : Finset (List Bool))
    (U : ℕ → Finset (List Bool)) (B Λ penalty γ : ℝ) (hB : 0 ≤ B) (hγ : 0 ≤ γ)
    (hmono : Monotone U) (hUV : ∀ j,U j ⊆ V) (helig : ∀ v ∈ V,B<T.vertexValue v)
    (hjoin : ∀ j,∀ v ∈ regularCollarRoots V Bad (U j),v.dropLast ∈ U (j+1))
    (hbadroot : ∀ j,∀ v ∈ forestRoots (U j),v ∈ Bad → v ∈ forestRoots V)
    (hloss : ∀ i,∀ v ∈ regularCollarRoots V Bad (U i),
      γ*T.effectiveWeight B v ≤ T.effectiveWeight B v.dropLast-T.effectiveWeight B v) (j : ℕ) :
    (∑ v ∈ U j,T.effectiveWeight B v*T.splitGain v B Λ) ≤
      collarBoundaryBudget T V Bad (U j) B Λ penalty-
        γ*(∑ i ∈ Finset.range j,collarBoundaryBudget T V Bad (U i) B Λ penalty)+
        (∑ v ∈ forestRoots V,T.effectiveWeight B v*actualValue T (U j) B Λ penalty v)+
        penalty*(∑ v ∈ U j,T.effectiveWeight B v) := by
  let value := fun i v => actualValue T (U i) B Λ penalty v
  let cost := fun v => (T.effectiveWeight B v.dropLast-T.effectiveWeight B v)*value j v
  have hcost : ∀ v ∈ forestNonroots (U j),0 ≤ cost v := by
    intro v hv
    exact mul_nonneg (sub_nonneg.mpr (parent_effectiveWeight_le T hT B hB v (Finset.mem_filter.mp hv).2.1))
      (actualValue_nonneg T (U j) B Λ penalty v)
  have hcharge := past_collar_boundary_charge V Bad U hmono hUV hjoin (Finset.range j) j
    (fun i hi => Finset.mem_range.mp hi) cost hcost
  have hpoint : ∀ i ∈ Finset.range j,∀ v ∈ regularCollarRoots V Bad (U i),
      γ*(T.effectiveWeight B v*value i v) ≤ cost v := by
    intro i hi v hv
    have hvne := (regularCollarRoots_parent V Bad (U i) (hUV i) v hv).2.2.1
    have hparent : 0 ≤ T.effectiveWeight B v.dropLast-T.effectiveWeight B v :=
      sub_nonneg.mpr (parent_effectiveWeight_le T hT B hB v hvne)
    have h1 := mul_le_mul_of_nonneg_right (hloss i v hv) (actualValue_nonneg T (U i) B Λ penalty v)
    have h2 := mul_le_mul_of_nonneg_left
      (actualValue_mono T (U i) (U j) B Λ penalty (hmono (Finset.mem_range.mp hi).le) v) hparent
    change γ*(T.effectiveWeight B v*value i v) ≤
      (T.effectiveWeight B v.dropLast-T.effectiveWeight B v)*value j v
    nlinarith only [h1,h2]
  have hpaid : γ*(∑ i ∈ Finset.range j,collarBoundaryBudget T V Bad (U i) B Λ penalty) ≤
      ∑ v ∈ forestNonroots (U j),cost v := by
    simp only [collarBoundaryBudget,Finset.mul_sum]
    exact (Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (hpoint i hi))).trans hcharge
  have hcover : forestRoots (U j) ⊆ regularCollarRoots V Bad (U j)∪forestRoots V := by
    intro v hv
    by_cases hr : v ∈ forestRoots V
    · exact Finset.mem_union_right _ hr
    · have hb : v ∉ Bad := fun hb => hr (hbadroot j v hv hb)
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hb,hr⟩)
  have hroot := Finset.sum_le_sum_of_subset_of_nonneg hcover
    (fun v hv hn => mul_nonneg (T.effectiveWeight_nonneg B v) (actualValue_nonneg T (U j) B Λ penalty v))
  have hsplit := sum_union_le_nonneg (regularCollarRoots V Bad (U j)) (forestRoots V)
    (fun v => T.effectiveWeight B v*value j v)
    (fun v => mul_nonneg (T.effectiveWeight_nonneg B v) (actualValue_nonneg T (U j) B Λ penalty v))
  have hbell := actual_marked_bellman T (U j) B Λ penalty hB (fun v hv => helig v (hUV j hv))
  rw [forest_edge_sum (U j) (fun p v => (T.effectiveWeight B p-T.effectiveWeight B v)*actualValue T (U j) B Λ penalty v)] at hbell
  have heq : (∑ v ∈ U j,T.effectiveWeight B v*(T.splitGain v B Λ-penalty))=
      (∑ v ∈ U j,T.effectiveWeight B v*T.splitGain v B Λ)-penalty*(∑ v ∈ U j,T.effectiveWeight B v) := by
    simp_rw [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro v hv
    ring
  rw [heq] at hbell
  change _ ≤ collarBoundaryBudget T V Bad (U j) B Λ penalty+
    (∑ v ∈ forestRoots V,T.effectiveWeight B v*value j v) at hsplit
  change _ ≤ (∑ v ∈ forestRoots (U j),T.effectiveWeight B v*value j v)-
    (∑ v ∈ forestNonroots (U j),cost v) at hbell
  linarith only [hbell,hroot,hsplit,hpaid]

end
end SilverAudit.Transport
