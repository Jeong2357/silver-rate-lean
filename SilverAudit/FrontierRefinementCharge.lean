-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TransportTargetBudget

namespace SilverAudit.Transport
open Bands SignedIntervals MeasureTheory Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 7500000

theorem cartesian_frontier_refinement_eq (xs : List ℝ) (B Λ y : ℝ) (hB : 0 ≤ B) :
    (∑ v ∈ (cartesianTree xs).frontierPaths (B+Real.exp y),
      (cartesianTree xs).frontierRefinementTerm v B Λ)=
        effectiveRefinementBudget xs.length (fun i => xs[i.val]) B Λ y := by
  rw [ScheduleTree.frontier_refinement_sum]
  have hc := cartesianTree_rank_cut xs (B+Real.exp y) (by linarith [Real.exp_pos y])
  rw [hc]
  rfl

/-- Every distinct good-edge source shadow charges its full actual D+A
term to the original signed refinement integral. -/
theorem frontier_refinement_shadow_charge : ∃ δ : ℝ,0<δ ∧ ∀ (xs : List ℝ) (R : Finset (List Bool))
    (B Λ η l r A : ℝ),
    let T := cartesianTree xs
    2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → l ≤ r →
    (∀ v ∈ R,∃ p : List Bool,∃ b : Bool,v=p++[b] ∧ T.IsGood p B Λ η ∧ T.IsGood v B Λ η) →
    (∀ v ∈ R,Real.log (T.vertexValue v-B) ∈ Icc l r) →
    (∫ y in l+Real.log Silver.rho/4..r+Real.log Silver.rho/2,
      Real.exp (Silver.nu*y)*effectiveRefinementBudget xs.length (fun j => xs[j.val]) B Λ y) ≤ A →
    (∑ v ∈ R,T.effectiveWeight B v*T.frontierRefinementTerm v B Λ) ≤
      A/shadowMass Silver.nu (Real.log Silver.rho/4) (Real.log Silver.rho/2) := by
  obtain ⟨δ,hδ,hfrontier⟩ := good_edge_shadow_frontier
  refine ⟨δ,hδ,?_⟩
  intro xs R B Λ η l r A
  dsimp only
  intro hB hΛ hη hηδ hlr hgood hlog hbudget
  let T := cartesianTree xs
  let n := Fintype.card R
  let e : Fin n ≃ R := (Fintype.equivFin R).symm
  let v : Fin n → List Bool := fun i => (e i).val
  let t : Fin n → ℝ := fun i => Real.log (T.vertexValue (v i)-B)
  let g : Fin n → ℝ := fun i => T.frontierRefinementTerm (v i) B Λ
  let Q : ℝ → ℝ := fun y => effectiveRefinementBudget xs.length (fun i => xs[i.val]) B Λ y
  let a := Real.log Silver.rho/4
  let b := Real.log Silver.rho/2
  have hinj : Function.Injective v := Subtype.val_injective.comp e.injective
  have ht : ∀ i,t i ∈ Icc l r := fun i => hlog (v i) (e i).property
  have hQ : IntervalIntegrable (fun y => Real.exp (Silver.nu*y)*Q y) volume (l+a) (r+b) :=
    weighted_thresholdState_integrable xs.length (fun i => xs[i.val]) B (l+a) (r+b)
      (fun K => rankRefinementBudget xs.length (fun i => xs[i.val]) K B Λ)
  have hpoint : ∀ y ∈ Icc (l+a) (r+b),
      (∑ i ∈ activeShadows n t a b y,g i) ≤ Q y+(0:ℝ)*(activeShadows n t a b y).card := by
    intro y hy
    let Active := activeShadows n t a b y
    have hsub : Active.image v ⊆ T.frontierPaths (B+Real.exp y) := by
      intro w hw
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨p,c,heq,hp,hv⟩ := hgood (v i) (e i).property
      have hshadow := (Finset.mem_filter.mp hi).2
      dsimp only [t,a,b] at hshadow
      rw [heq] at hv hshadow ⊢
      exact hfrontier T p c B Λ η (cartesianTree_valid _) hB hΛ hη hηδ hp hv y ⟨hshadow.1.le,hshadow.2⟩
    have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun w hw hn => T.frontierRefinementTerm_nonneg w B Λ hΛ)
    rw [Finset.sum_image (fun i hi j hj heq => hinj heq),cartesian_frontier_refinement_eq xs B Λ y (by linarith)] at hs
    simpa only [zero_mul,add_zero] using hs
  have hc := shadow_charging n t g Q Silver.nu a b l r 0 A Silver.nu_positive
    (by dsimp only [a,b]; linarith [Silver.log_rho_positive]) hlr ht hQ hbudget hpoint
  have heq : ∀ i,Real.exp (Silver.nu*t i)=T.effectiveWeight B (v i) := by
    intro i
    obtain ⟨p,c,heq,hp,hv⟩ := hgood (v i) (e i).property
    exact T.exp_effectiveWeight B (v i) hv.1
  simp_rw [heq] at hc
  have hsum : (∑ i : Fin n,T.effectiveWeight B (v i)*g i)=
      ∑ w ∈ R,T.effectiveWeight B w*T.frontierRefinementTerm w B Λ := by
    rw [← Finset.sum_coe_sort R (fun w => T.effectiveWeight B w*T.frontierRefinementTerm w B Λ)]
    exact Fintype.sum_equiv e _ _ (fun i => rfl)
  simpa only [zero_mul,add_zero,hsum] using hc

/-- The actual band roots are upper-cut gaps, so their complete pruning
budget is bounded by the proved endpoint refinement density. -/
theorem band_root_value_budget (xs : List ℝ) (U : Finset (List Bool)) (B Λ penalty l r P : ℝ)
    (hB : 0 ≤ B) (hΛ : 0 ≤ Λ)
    (hvalues : ∀ v ∈ forestRoots ((cartesianTree xs).effectiveOpenBand B l r),
      actualValue (cartesianTree xs) U B Λ penalty v ≤ (cartesianTree xs).frontierRefinementTerm v B Λ)
    (hpoint : Real.exp (Silver.nu*r)*effectiveRefinementBudget xs.length (fun i => xs[i.val]) B Λ r ≤ P) :
    (∑ v ∈ forestRoots ((cartesianTree xs).effectiveOpenBand B l r),
      (cartesianTree xs).effectiveWeight B v*actualValue (cartesianTree xs) U B Λ penalty v) ≤ P := by
  let T := cartesianTree xs
  let R := forestRoots (T.effectiveOpenBand B l r)
  have hweight : ∀ v ∈ R,T.effectiveWeight B v ≤ Real.exp (Silver.nu*r) := by
    intro v hv
    have hband := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
    have hvB := (Finset.mem_filter.mp hband).2.1
    have hvhi := (Finset.mem_filter.mp hband).2.2.2
    rw [← T.exp_effectiveWeight B v hvB]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hvhi Silver.nu_positive.le)
  have hs := Finset.sum_le_sum (fun v hv =>
    (mul_le_mul_of_nonneg_left (hvalues v hv) (T.effectiveWeight_nonneg B v)).trans
      (mul_le_mul_of_nonneg_right (hweight v hv) (T.frontierRefinementTerm_nonneg v B Λ hΛ)))
  rw [← Finset.mul_sum] at hs
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (band_roots_frontier T (cartesianTree_valid _) B l r)
    (fun v hv hn => T.frontierRefinementTerm_nonneg v B Λ hΛ)
  rw [cartesian_frontier_refinement_eq xs B Λ r hB] at hsub
  exact hs.trans ((mul_le_mul_of_nonneg_left hsub (Real.exp_nonneg _)).trans hpoint)

end
end SilverAudit.Transport
