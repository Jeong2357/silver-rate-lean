-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RightChainWeights

namespace SilverAudit.Bands
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 3800000

theorem cartesian_shadow_negative_set : ∃ δ : ℝ,0<δ ∧ ∀ (xs : List ℝ) (S : Finset (List Bool))
    (B Λ η l r A : ℝ),
    let T := cartesianTree xs
    2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → l ≤ r →
    (∀ v ∈ S,T.IsGood v B Λ η ∧ ∃ p : List Bool,∃ b : Bool,v=p++[b] ∧ T.IsGood p B Λ η) →
    (∀ v ∈ S,Real.log (T.vertexValue v-B) ∈ Icc l r) →
    (∫ y in l+Real.log Silver.rho/4..r+Real.log Silver.rho/2,
      Real.exp (Silver.nu*y)*effectiveMassDeficit xs.length (fun j => xs[j.val]) B Λ y) ≤ A →
    (∑ v ∈ S,T.effectiveWeight B v*T.frontierNegativeTerm v B Λ) ≤
      A/shadowMass Silver.nu (Real.log Silver.rho/4) (Real.log Silver.rho/2) := by
  obtain ⟨δ,hδ,hbound⟩ := cartesian_shadow_negative_budget
  refine ⟨δ,hδ,?_⟩
  intro xs S B Λ η l r A
  dsimp only
  intro hB hΛ hη hηδ hlr hgood hlogs hbudget
  classical
  let T := cartesianTree xs
  let e := S.equivFin.symm
  have hex : ∀ i : Fin S.card,∃ p : List Bool,∃ b : Bool,(e i).val=p++[b] ∧ T.IsGood p B Λ η :=
    fun i => (hgood _ (e i).property).2
  choose parents sides heq hparents using hex
  have hinj : Function.Injective (fun i => parents i++[sides i]) := by
    intro i j h
    apply e.injective
    apply Subtype.ext
    rw [heq i,heq j]
    exact h
  have hg : ∀ i : Fin S.card,T.IsGood (parents i) B Λ η ∧ T.IsGood (parents i++[sides i]) B Λ η := by
    intro i
    exact ⟨hparents i,by rw [← heq i]; exact (hgood _ (e i).property).1⟩
  have ht : ∀ i : Fin S.card,Real.log (T.vertexValue (parents i++[sides i])-B) ∈ Icc l r := by
    intro i
    rw [← heq i]
    exact hlogs _ (e i).property
  have hb := hbound xs S.card parents sides B Λ η l r A hinj hB hΛ hη hηδ hlr hg ht hbudget
  simp_rw [← heq] at hb
  change (∑ i : Fin S.card,T.effectiveWeight B (S.equivFin.symm i).val*
    T.frontierNegativeTerm (S.equivFin.symm i).val B Λ) ≤ _ at hb
  rw [sum_finset_equivFin S (fun v => T.effectiveWeight B v*T.frontierNegativeTerm v B Λ)] at hb
  exact hb

def ScheduleTree.Cancels (T : ScheduleTree) (p : List Bool) (η : ℝ) : Prop :=
  η*SignedIntervals.positiveMass (T.descend p).schedule<
    SignedIntervals.positiveMass (T.descend p).schedule-SignedIntervals.prefixMax (T.descend p).schedule

/-- Good cancellation intervals with a good parent have a total weight
paid by the actual negative-mass integral, at cost proportional to eta. -/
theorem cancellation_shadow_weight : ∃ δ : ℝ,0<δ ∧ δ ≤ 1/4 ∧ ∀ (xs : List ℝ) (S : Finset (List Bool))
    (B Λ η l r A : ℝ),
    let T := cartesianTree xs
    2 ≤ B → 0 ≤ Λ → 0<η → η ≤ δ → l ≤ r →
    (∀ v ∈ S,T.IsJointGood v B Λ η ∧ terminalPathPadding v Λ=0 ∧
      B ≤ (T.vertexValue v-B)/4 ∧ T.Cancels v η ∧
      ∃ p : List Bool,∃ b : Bool,v=p++[b] ∧ T.IsGood p B Λ η) →
    (∀ v ∈ S,Real.log (T.vertexValue v-B) ∈ Icc l r) →
    (∫ y in l+Real.log Silver.rho/4..r+Real.log Silver.rho/2,
      Real.exp (Silver.nu*y)*effectiveMassDeficit xs.length (fun j => xs[j.val]) B Λ y) ≤ A →
    (∑ v ∈ S,T.effectiveWeight B v) ≤
      2*A/(η*shadowMass Silver.nu (Real.log Silver.rho/4) (Real.log Silver.rho/2)) := by
  obtain ⟨δ0,hδ0,hshadow⟩ := cartesian_shadow_negative_set
  let δ := min δ0 (1/4)
  have hδ : 0<δ := lt_min hδ0 (by norm_num)
  refine ⟨δ,hδ,min_le_right _ _,?_⟩
  intro xs S B Λ η l r A
  dsimp only
  intro hB hΛ hη hηδ hlr hgood hlogs hbudget
  let T := cartesianTree xs
  have hηq : η ≤ 1/4 := hηδ.trans (min_le_right _ _)
  have hb := hshadow xs S B Λ η l r A hB hΛ hη.le (hηδ.trans (min_le_left _ _)) hlr
    (fun v hv => ⟨(hgood v hv).1.1,(hgood v hv).2.2.2.2⟩) hlogs hbudget
  have hcost : (η/2)*(∑ v ∈ S,T.effectiveWeight B v) ≤
      ∑ v ∈ S,T.effectiveWeight B v*T.frontierNegativeTerm v B Λ := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v hv
    have hg := hgood v hv
    have hc := cancellation_mass_cost T (cartesianTree_valid xs) v B Λ η hB hΛ hη.le hηq
      hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1.le
    have hm := mul_le_mul_of_nonneg_left hc (T.effectiveWeight_nonneg B v)
    nlinarith only [hm]
  have hmass := shadowMass_positive Silver.nu (Real.log Silver.rho/4) (Real.log Silver.rho/2)
    Silver.nu_positive (by linarith [Silver.log_rho_positive])
  apply (le_div_iff₀ (mul_pos hη hmass)).mpr
  have hbase := (le_div_iff₀ hmass).mp (hcost.trans hb)
  nlinarith only [hbase]

end
end SilverAudit.Bands
