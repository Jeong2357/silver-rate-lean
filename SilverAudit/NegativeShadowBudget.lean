-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CancellationMassCost

namespace SilverAudit.Bands
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 4000000

/-- Actual good-edge shadows charge literal signed-to-positive interval
mass deficits to the proved negative-mass integral. -/
theorem cartesian_shadow_negative_budget : ∃ δ : ℝ,0<δ ∧ ∀ (xs : List ℝ) (n : ℕ)
    (parents : Fin n → List Bool) (side : Fin n → Bool) (B Λ η l r A : ℝ),
    let T := cartesianTree xs
    let v := fun i => parents i++[side i]
    Function.Injective v → 2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → l ≤ r →
    (∀ i,T.IsGood (parents i) B Λ η ∧ T.IsGood (v i) B Λ η) →
    (∀ i,Real.log (T.vertexValue (v i)-B) ∈ Icc l r) →
    (∫ y in l+Real.log Silver.rho/4..r+Real.log Silver.rho/2,
      Real.exp (Silver.nu*y)*effectiveMassDeficit xs.length (fun j => xs[j.val]) B Λ y) ≤ A →
    (∑ i : Fin n,T.effectiveWeight B (v i)*T.frontierNegativeTerm (v i) B Λ) ≤
      A/shadowMass Silver.nu (Real.log Silver.rho/4) (Real.log Silver.rho/2) := by
  obtain ⟨δ,hδ,hfrontier⟩ := good_edge_shadow_frontier
  refine ⟨δ,hδ,?_⟩
  intro xs n parents side B Λ η l r A
  dsimp only
  intro hinj hB hΛ hη hηδ hlr hgood ht hbudget
  let T := cartesianTree xs
  let v := fun i => parents i++[side i]
  let a := Real.log Silver.rho/4
  let b := Real.log Silver.rho/2
  let t := fun i => Real.log (T.vertexValue (v i)-B)
  let g := fun i => T.frontierNegativeTerm (v i) B Λ
  let R := fun y => effectiveMassDeficit xs.length (fun j => xs[j.val]) B Λ y
  have hB0 : 0<B := by linarith
  have hab : a<b := by dsimp [a,b]; linarith [Silver.log_rho_positive]
  have hR : IntervalIntegrable (fun y => Real.exp (Silver.nu*y)*R y) volume (l+a) (r+b) :=
    weighted_effectiveMassDeficit_integrable xs.length (fun j => xs[j.val]) B Λ (l+a) (r+b) hB0 hΛ
  have hpoint : ∀ y ∈ Icc (l+a) (r+b),
      (∑ i ∈ activeShadows n t a b y,g i) ≤ R y+(0:ℝ)*(activeShadows n t a b y).card := by
    intro y hy
    let S := activeShadows n t a b y
    let active := S.image v
    have hfront : active ⊆ T.frontierPaths (B+Real.exp y) := by
      intro p hp
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
      have hshadow := (Finset.mem_filter.mp hi).2
      exact hfrontier T (parents i) (side i) B Λ η (cartesianTree_valid xs) hB hΛ hη hηδ
        (hgood i).1 (hgood i).2 y ⟨hshadow.1.le,hshadow.2⟩
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hfront
      (fun p hp hnot => T.frontierNegativeTerm_nonneg p B Λ hB0 hΛ)
    rw [Finset.sum_image (fun i hi j hj heq => hinj heq),cartesian_frontier_negative_eq xs B Λ y hB0.le] at hsum
    simpa only [zero_mul,add_zero] using hsum
  have hcharge := shadow_charging n t g R Silver.nu a b l r 0 A Silver.nu_positive hab hlr ht hR hbudget hpoint
  have heq : ∀ i,Real.exp (Silver.nu*t i)=T.effectiveWeight B (v i) :=
    fun i => T.exp_effectiveWeight B (v i) (hgood i).2.1
  simp_rw [heq] at hcharge
  simpa only [zero_mul,add_zero] using hcharge

end
end SilverAudit.Bands
