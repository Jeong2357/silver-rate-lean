-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CollarParameters

namespace SilverAudit.Transport
open Bands MeasureTheory Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 9000000

/-- Finite source collar estimate for literal shortest distances, literal
Bellman values and the actual excluded family. Only the previously proved
analytic budgets remain as explicit inputs at this finite interface. -/
theorem finite_neighborhood_estimate : ∃ δ C0 ell : ℝ,0<δ ∧ 0<C0 ∧ Real.log Silver.rho<ell ∧
    ∀ (xs : List ℝ) (A : Finset (List Bool)) (B Λ η l r L u W β Ct P Q eta κ0 κ1 c0 : ℝ) (J : ℕ),
    let T := cartesianTree xs
    let V := T.effectiveOpenBand B l r
    let Bad := transportExcluded T A B Λ η l r L
    let U := fun j : ℕ => collarSet V (bandDistance T V Bad B) (κ0*Real.log u+j*ell)
    2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → l ≤ r → 0 ≤ L → L ≤ κ0*Real.log u →
    1 ≤ u → 0 ≤ W → 0 ≤ Ct → 0 ≤ Q → 0 ≤ eta → c0 ≤ 1 → β+C0*κ1 ≤ 1-c0 →
    (∀ j : ℕ,j ≤ J → κ0*Real.log u+j*ell ≤ κ1*Real.log u) →
    (∀ v ∈ A,T.IsJointGood v B Λ η) →
    (∑ v ∈ Bad,T.effectiveWeight B v) ≤ Ct*W*u^β →
    (∀ U' : Finset (List Bool),U' ⊆ V → PruningConclusion T U' B Λ (eta/u)) →
    (∫ y in l+Real.log Silver.rho/4..r+Real.log Silver.rho/2,
      Real.exp (Silver.nu*y)*effectiveRefinementBudget xs.length (fun i => xs[i.val]) B Λ y) ≤ P*W →
    Real.exp (Silver.nu*r)*effectiveRefinementBudget xs.length (fun i => xs[i.val]) B Λ r ≤ Q*W/u →
    ∃ budget : ℕ → ℝ,(∀ j,0 ≤ budget j) ∧
      (∑ j ∈ Finset.range (J+1),budget j) ≤
        (P/shadowMass Silver.nu (Real.log Silver.rho/4) (Real.log Silver.rho/2))*W ∧
      ∀ j : ℕ,j ≤ J → (∑ v ∈ U j,T.effectiveWeight B v*T.splitGain v B Λ) ≤
        budget j-(1/4:ℝ)*(∑ i ∈ Finset.range j,budget i)+(Q+16*Ct*eta)*W*u^(-c0) := by
  obtain ⟨δg,ell,hδg,hell,hgeometry⟩ := actual_transport_collar_geometry
  obtain ⟨δv,C0,hδv,hC0,hvolume⟩ := band_collar_volume
  obtain ⟨δs,hδs,hsum⟩ := collar_boundary_budget_sum
  let δ := min δg (min δv δs)
  have hδ : 0<δ := lt_min hδg (lt_min hδv hδs)
  refine ⟨δ,C0,ell,hδ,hC0,hell,?_⟩
  intro xs A B Λ η l r L u W β Ct P Q eta κ0 κ1 c0 J
  dsimp only
  intro hB hΛ hη hηδ hlr hL hτ0 hu hW hCt hQ heta hc0 hgap hradii hA hTarget hPruning hIntegrated hEndpoint
  let T := cartesianTree xs
  let V := T.effectiveOpenBand B l r
  let Bad := transportExcluded T A B Λ η l r L
  let U := fun j : ℕ => collarSet V (bandDistance T V Bad B) (κ0*Real.log u+j*ell)
  let budget := fun j => collarBoundaryBudget T V Bad (U j) B Λ (eta/u)
  have hηg : η ≤ δg := hηδ.trans (min_le_left _ _)
  have hηv : η ≤ δv := hηδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηs : η ≤ δs := hηδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hgeo : CollarGeometry T V Bad U B Λ η := hgeometry T A B Λ η l r L (κ0*Real.log u)
    (cartesianTree_valid _) hB hΛ hη hηg hL hτ0 hA
  have hlog : ∀ v ∈ V,Real.log (T.vertexValue v-B) ∈ Icc l r :=
    fun v hv => (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.2
  have hTotal := hsum xs V Bad U (Finset.range (J+1)) B Λ η (eta/u) l r (P*W)
    hB hΛ hη hηs hlr hgeo hlog (fun j hj => hPruning (U j) (hgeo.subset j)) hIntegrated
  refine ⟨budget,fun j => collarBoundaryBudget_nonneg _ _ _ _ _ _ _,?_,?_⟩
  · have hid : (P*W)/shadowMass Silver.nu (Real.log Silver.rho/4) (Real.log Silver.rho/2)=
        (P/shadowMass Silver.nu (Real.log Silver.rho/4) (Real.log Silver.rho/2))*W := by ring
    rwa [hid] at hTotal
  · intro j hj
    have hBell := actual_collar_bellman T (cartesianTree_valid _) V Bad U B Λ (eta/u) (1/4)
      (by linarith) (by norm_num) hgeo.monotone hgeo.subset hgeo.eligible hgeo.join hgeo.bad_roots hgeo.loss j
    have hRoot := band_root_value_budget xs (U j) B Λ (eta/u) l r (Q*W/u) (by linarith) hΛ
      (fun v hv => ((hPruning (U j) (hgeo.subset j)).bounds v).2) hEndpoint
    have hτ : 0 ≤ κ0*Real.log u+j*ell := by
      have hell0 : 0<ell := Silver.log_rho_positive.trans hell
      have hτ0pos := hL.trans hτ0
      positivity
    have hVol := hvolume T V Bad B Λ η (κ0*Real.log u+j*ell) hB hΛ hη hηv hτ
      (transportExcluded_subset T A B Λ η l r L) (transportExcluded_roots T A B Λ η l r L)
      hgeo.eligible (fun v hv => (outside_transport_good T A B Λ η l r L hA v hv).1)
    have hTargetScale := mul_le_mul_of_nonneg_left hTarget
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) (Real.exp_nonneg (C0*(κ0*Real.log u+j*ell))))
    have hVol' : (∑ v ∈ U j,T.effectiveWeight B v) ≤
        16*Real.exp (C0*(κ0*Real.log u+j*ell))*(Ct*W*u^β) := hVol.trans hTargetScale
    have hError := collar_error_bound u W β C0 κ1 c0 Ct Q eta (κ0*Real.log u+j*ell)
      (∑ v ∈ U j,T.effectiveWeight B v) hu hW hC0.le hCt hQ heta hc0 hgap (hradii j hj) hVol'
    change _ ≤ budget j-(1/4:ℝ)*(∑ i ∈ Finset.range j,budget i)+
      (∑ v ∈ forestRoots V,T.effectiveWeight B v*actualValue T (U j) B Λ (eta/u) v)+
      (eta/u)*(∑ v ∈ U j,T.effectiveWeight B v) at hBell
    linarith only [hBell,hRoot,hError]

end
end SilverAudit.Transport
