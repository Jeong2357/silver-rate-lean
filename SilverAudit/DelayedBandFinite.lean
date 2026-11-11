-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.DisjointCharge

namespace SilverAudit.Bands
open Silver Set SignedIntervals
noncomputable section
set_option maxHeartbeats 5000000

/-- The complete finite delayed-band charging inequality, on actual signed
Cartesian masses. Every excess and every terminal threshold interval is
charged at most once by the constructed maximal-mass descents. -/
theorem delayed_band_finite : ∃ ell δ C : ℝ,0<ell ∧ 0<δ ∧ 0<C ∧
    ∀ (T : ScheduleTree) (B Λ η l r : ℝ),T.Cartesian → 2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ →
      (∑ p ∈ T.delayedGoodVertices B Λ η l r ell,T.effectiveWeight B p) ≤
        C*((∑ p ∈ T.effectiveVertexBand B l r,T.splitExcess p B Λ)+
          ∑ p ∈ T.frontierPaths (B+Real.exp l),(T.paddedMass p B Λ)^nu) := by
  obtain ⟨ε,δ0,C,hε,hε1,hδ0,hC,hdescentBudget⟩ := delayed_descent_budget
  let ell := -Real.log ε
  let δ := min δ0 (1/4)
  have hell : 0<ell := (delayed_width ε hε (by linarith)).1
  have hδ : 0<δ := lt_min hδ0 (by norm_num)
  refine ⟨ell,δ,C,hell,hδ,hC,fun T B Λ η l r hT hB hΛ hη hηδ => ?_⟩
  classical
  have hη0 : η ≤ δ0 := hηδ.trans (min_le_left _ _)
  have hη1 : η ≤ 1/4 := hηδ.trans (min_le_right _ _)
  let P := T.delayedGoodVertices B Λ η l r ell
  let e := P.equivFin.symm
  let parents : Fin P.card → List Bool := fun i => (e i).val
  have hP : ∀ i : Fin P.card,
      parents i ∈ T.effectiveVertexBand B l r ∧ T.IsGood (parents i) B Λ η ∧
        ∃ b : Bool,T.DelayedChild (parents i) b B l ell := by
    intro i
    exact Finset.mem_filter.mp (e i).property
  have hchoose : ∀ i : Fin P.card,∃ b : Bool,T.DelayedChild (parents i) b B l ell := fun i => (hP i).2.2
  choose sides hsides using hchoose
  let starts : Fin P.card → List Bool := fun i => parents i++[sides i]
  let S : Fin P.card → ℝ := fun i => T.paddedMass (starts i) B Λ
  let θ := B+Real.exp l
  have hθ : 0 ≤ θ := by dsimp [θ]; linarith [Real.exp_pos l]
  have hchooseD : ∀ i : Fin P.card,∃ d : List Bool,MaxMassDescent T B Λ θ (S i) (starts i) d := by
    intro i
    exact maxMassDescent_exists T (starts i) B Λ θ (S i) hθ
  choose paths hpaths using hchooseD
  let chains : Fin P.card → Finset (List Bool) := fun i => descentVertices (starts i) (paths i)
  let ends : Fin P.card → List Bool := fun i => starts i++paths i
  have hgeometry := fun i => delayed_child_descent_data T hT (parents i) (paths i) (sides i)
    B Λ η l r ε hB hΛ hη hη1 hε hε1 (hP i).1 (hP i).2.1 (hsides i) (hpaths i)
  have hfamily : ∀ i : Fin P.card,
      (∀ q ∈ chains i,¬T.IsGood q B Λ η) ∧
      (S i)^nu ≤ C*((∑ q ∈ chains i,T.splitExcess q B Λ)+
        if T.vertexValue (ends i) ≤ θ then (T.paddedMass (ends i) B Λ)^nu else 0) := by
    intro i
    exact hdescentBudget T (starts i) (paths i) B Λ θ η (S i) hB hΛ
      (by dsimp [θ]; linarith [Real.exp_pos l]) hη hη0 (hgeometry i).2.1 rfl (hpaths i)
      (fun q hq => ((hgeometry i).2.2.1 q hq).1)
  have hparents : Function.Injective parents := by
    intro i j heq
    exact e.injective (Subtype.ext heq)
  have hstarts : Function.Injective starts := by
    intro i j heq
    exact hparents (child_path_injective (parents i) (parents j) (sides i) (sides j) heq)
  have hdis : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin P.card))) chains := by
    intro i hi j hj hne
    exact descent_vertices_disjoint (fun q => T.IsGood q B Λ η) (parents i) (parents j) (paths i) (paths j)
      (sides i) (sides j) (fun heq => hne (hstarts heq)) (hP i).2.1 (hP j).2.1 (hfamily i).1 (hfamily j).1
  have hends : Function.Injective ends := by
    intro i j heq
    by_contra hne
    exact descent_endpoints_ne (fun q => T.IsGood q B Λ η) (parents i) (parents j) (paths i) (paths j)
      (sides i) (sides j) (fun heq => hne (hstarts heq)) (hP i).2.1 (hP j).2.1 (hfamily i).1 (hfamily j).1 heq
  have hchainSum : (∑ i : Fin P.card,∑ q ∈ chains i,T.splitExcess q B Λ) ≤
      ∑ p ∈ T.effectiveVertexBand B l r,T.splitExcess p B Λ := by
    apply disjoint_family_sum_le Finset.univ chains (T.effectiveVertexBand B l r) (fun q => T.splitExcess q B Λ) hdis
    · intro i hi q hq
      exact ((hgeometry i).2.2.1 q hq).2
    · intro q hq
      exact T.splitExcess_nonneg q B Λ hB hΛ (Finset.mem_filter.mp hq).2.1
  have hendSum : (∑ i : Fin P.card,if T.vertexValue (ends i) ≤ θ then (T.paddedMass (ends i) B Λ)^nu else 0) ≤
      ∑ q ∈ T.frontierPaths θ,(T.paddedMass q B Λ)^nu := by
    apply partial_injective_sum_le Finset.univ (fun i => T.vertexValue (ends i) ≤ θ) ends
      (T.frontierPaths θ) (fun q => (T.paddedMass q B Λ)^nu) (fun i hi j hj heq => hends heq)
    · intro i hi hend
      exact (hgeometry i).2.2.2 hend
    · intro q hq
      apply Real.rpow_nonneg
      unfold ScheduleTree.paddedMass
      linarith [prefixMax_nonneg (T.descend q).schedule,terminalPathPadding_nonneg q Λ hΛ]
  have hweight : ∀ i : Fin P.card,T.effectiveWeight B (parents i) ≤ (S i)^nu := by
    intro i
    have hh := Real.rpow_le_rpow (sub_nonneg.mpr (hP i).2.1.1.le)
      (T.good_child_mass_lower (parents i) (sides i) B Λ η hB hΛ hη hη1 (hP i).2.1) nu_positive.le
    simpa only [ScheduleTree.effectiveWeight,max_eq_left (sub_nonneg.mpr (hP i).2.1.1.le)] using hh
  have hsum : (∑ i : Fin P.card,T.effectiveWeight B (parents i)) ≤
      C*((∑ q ∈ T.effectiveVertexBand B l r,T.splitExcess q B Λ)+
        ∑ q ∈ T.frontierPaths θ,(T.paddedMass q B Λ)^nu) := by
    calc
      _ ≤ ∑ i : Fin P.card,(S i)^nu := Finset.sum_le_sum (fun i _ => hweight i)
      _ ≤ ∑ i : Fin P.card,C*((∑ q ∈ chains i,T.splitExcess q B Λ)+
          if T.vertexValue (ends i) ≤ θ then (T.paddedMass (ends i) B Λ)^nu else 0) :=
        Finset.sum_le_sum (fun i _ => (hfamily i).2)
      _ = C*((∑ i : Fin P.card,∑ q ∈ chains i,T.splitExcess q B Λ)+
          ∑ i : Fin P.card,if T.vertexValue (ends i) ≤ θ then (T.paddedMass (ends i) B Λ)^nu else 0) := by
        rw [← Finset.mul_sum,Finset.sum_add_distrib]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hchainSum hendSum) hC.le
  change (∑ i : Fin P.card,T.effectiveWeight B (P.equivFin.symm i).val) ≤ _ at hsum
  rw [sum_finset_equivFin P (T.effectiveWeight B)] at hsum
  exact hsum

end
end SilverAudit.Bands
