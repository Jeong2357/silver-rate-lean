-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.FiniteNeighborhoodEstimate

namespace SilverAudit.Transport
open Bands Tiles Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 9000000

def collarCount (κ0 κ1 ell u : ℝ) : ℕ := ⌊((κ1-κ0)*Real.log u)/ell⌋₊

def NeighborhoodConclusion (T : ScheduleTree) (A : Finset (List Bool))
    (B Λ η l r L u W c0 κ0 κ1 ell C : ℝ) : Prop :=
  let V := T.effectiveOpenBand B l r
  let Bad := transportExcluded T A B Λ η l r L
  let U := fun j : ℕ => collarSet V (bandDistance T V Bad B) (κ0*Real.log u+j*ell)
  let J := collarCount κ0 κ1 ell u
  ∃ budget : ℕ → ℝ,(∀ j,0 ≤ budget j) ∧
    (∑ j ∈ Finset.range (J+1),budget j) ≤ C*W ∧
    ∀ j : ℕ,j ≤ J → (∑ v ∈ U j,T.effectiveWeight B v*T.splitGain v B Λ) ≤
      budget j-(1/4:ℝ)*(∑ i ∈ Finset.range j,budget i)+C*W*u^(-c0)

/-- Uniform actual-band neighborhoods, with the upper endpoint density
as the finite interface to the already proved dyadic boundary selection. -/
theorem band_neighborhoods_from_endpoint (D : CounterexampleRanks) (ξ c1 θ a Q : ℝ)
    (hξ : 0<ξ) (hc1 : 0<c1) (hc1small : c1<1/16) (hθ : 0<θ) (hθ1 : θ<1)
    (ha : 0<a) (ha2 : 2*a<1) (hQ : 0 ≤ Q) :
    ∃ L L0 β Ct cstar c0 κ0 κ1 ell C : ℝ,
      0<L ∧ 2*Real.log Silver.rho+2 ≤ L0 ∧ β<1 ∧ 0<Ct ∧ 0<cstar ∧
      0<c0 ∧ 0<κ0 ∧ κ0<κ1 ∧ Real.log Silver.rho<ell ∧ 0<C ∧
      ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ᶠ k in atTop,
      ∀ u : ℝ,u0 ≤ u → (1+3*ξ)*u ≤ (1-θ)*rankX D k →
      let xs := D.sequence.schedules k
      let T := cartesianTree xs
      let B := Real.exp (c1*u)
      let Λ := counterPadding D.sequence k
      let η := u^(-a)
      ∀ l r lo hi : ℝ,Real.log (Real.exp (u/4)-B) ≤ l → l ≤ r →
        r ≤ Real.log (Real.exp ((1+2*ξ)*u)-B) →
        Real.log (Real.exp (u/4)-B) ≤ lo → lo ≤ hi → hi ≤ Real.log (Real.exp ((1+2*ξ)*u)-B) →
        lo ≤ l → r+Real.log Silver.rho/2 ≤ hi →
        Real.exp (Silver.nu*r)*effectiveRefinementBudget xs.length (fun i => xs[i.val]) B Λ r ≤ Q*rankW D k/u →
      let S := T.jointGoodVertices (T.effectiveOpenBand B l r) B Λ η
      let Outer := T.jointGoodVertices (T.effectiveVertexBand B lo hi) B Λ η
      ∃ M : Finset (List Bool),M ⊆ S ∧
        let A := admissibleTiles T Outer M u B Λ η L l r
        let Bad := transportExcluded T A B Λ η l r L0
        A ⊆ S ∧ (∑ v ∈ Bad,T.effectiveWeight B v) ≤ Ct*rankW D k*u^β ∧
          (∑ v ∈ A,T.effectiveWeight B v*max (completeScore T v (tileDepth u) Λ cstar) 0) ≤ Ct*rankW D k ∧
          NeighborhoodConclusion T A B Λ η l r L0 u (rankW D k) c0 κ0 κ1 ell C := by
  classical
  obtain ⟨L,L0,β,Ct,cstar,hL,hL0,hβ,hCt,hcstar,ut,hut,ht⟩ :=
    transport_band_selection D ξ c1 θ a hξ hc1 hc1small hθ hθ1 ha ha2
  obtain ⟨δ,C0,ell,hδ,hC0,hell,hfinite⟩ := finite_neighborhood_estimate
  obtain ⟨κ0,κ1,c0,hκ0,hκ01,hc0,hc01,hgap⟩ := collar_parameters β C0 hβ hC0
  obtain ⟨ur,hur,hradii⟩ := collar_radius_data κ0 κ1 ell L0 hκ0 hκ01 (Silver.log_rho_positive.trans hell)
  obtain ⟨eta,up,heta,hup,hpruning⟩ := pruning_lemma c1 hc1
  obtain ⟨P,hP,ub,hub,hbudgets⟩ := uniform_band_budgets D ξ c1 θ hξ hc1 hc1small hθ hθ1
  obtain ⟨uη,huη⟩ := eventually_atTop.mp ((tendsto_rpow_neg_atTop ha).eventually_le_const hδ)
  let Cs := shadowMass Silver.nu (Real.log Silver.rho/4) (Real.log Silver.rho/2)
  have hCs : 0<Cs := shadowMass_positive _ _ _ Silver.nu_positive (by linarith [Silver.log_rho_positive])
  let C := P/Cs+Q+16*Ct*eta+1
  have hC : 0<C := by dsimp only [C]; positivity
  let u0 := max ut (max ur (max up (max ub uη)))
  refine ⟨L,L0,β,Ct,cstar,c0,κ0,κ1,ell,C,hL,hL0,hβ,hCt,hcstar,hc0,hκ0,hκ01,hell,hC,u0,hut.trans (le_max_left _ _),?_⟩
  filter_upwards [ht,hbudgets,rankHeight_eventually_positive D] with k htk hbk hh
  intro u hu hmargin
  have hlimits := hu
  dsimp only [u0] at hlimits
  simp only [max_le_iff] at hlimits
  obtain ⟨hut',hur',hup',hub',huη'⟩ := hlimits
  have hu1 : 1 ≤ u := hut.trans hut'
  have hu0 : 0<u := by linarith
  let xs := D.sequence.schedules k
  let T := cartesianTree xs
  let B := Real.exp (c1*u)
  let Λ := counterPadding D.sequence k
  let η := u^(-a)
  let W := rankW D k
  have hW : 0 ≤ W := (mul_pos (by positivity) (Real.rpow_pos_of_pos hh _)).le
  have hΛ : 0 ≤ Λ := by linarith [D.padding_large k]
  have hη : 0 ≤ η := Real.rpow_nonneg hu0.le _
  have hηδ : η ≤ δ := huη u huη'
  have hBud := hbk u hub' hmargin
  have hB : 2 ≤ B := hBud.pad_large
  dsimp only
  intro l r lo hi hl hlr hr hlo hlohi hhi hlol hrhi hEndpoint
  obtain ⟨M,hM,hAS,hTarget,hScore⟩ := htk u hut' hmargin l r lo hi hl hlr hr hlo hlohi hhi hlol hrhi
  let Outer := T.jointGoodVertices (T.effectiveVertexBand B lo hi) B Λ η
  let A := admissibleTiles T Outer M u B Λ η L l r
  let V := T.effectiveOpenBand B l r
  have hA : ∀ v ∈ A,T.IsJointGood v B Λ η := fun v hv => (Finset.mem_filter.mp (hAS hv)).2
  have hPruning : ∀ U : Finset (List Bool),U ⊆ V → PruningConclusion T U B Λ (eta/u) := by
    intro U hU
    apply hpruning eta le_rfl u hup' T Λ hΛ U
    intro v hv
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hU hv)).1).2.1
  have hBL : B<Real.exp (u/8) := Real.exp_lt_exp.mpr (by nlinarith)
  have hlow : Real.log (Real.exp (u/8)-B) ≤ l+Real.log Silver.rho/4 := by
    have hh := Real.log_le_log (sub_pos.mpr hBL)
      (sub_le_sub_right (Real.exp_le_exp.mpr (show u/8 ≤ u/4 by linarith)) B)
    linarith only [hh,hl,Silver.log_rho_positive]
  have hhigh : r+Real.log Silver.rho/2 ≤ Real.log (Real.exp ((1+3*ξ)*u)-B) := by
    have hslide := hBud.sliding
    have hlogu : 0 ≤ Silver.nu⁻¹*Real.log u := mul_nonneg (inv_nonneg.mpr Silver.nu_positive.le) (Real.log_nonneg hu1)
    linarith only [hr,hslide,hlogu,Silver.log_rho_positive]
  have hIntegrated := hBud.refinement_integrated _ _ hlow (by linarith [Silver.log_rho_positive]) hhigh
  obtain ⟨hτ0,hradius⟩ := hradii u hur'
  have hL0pos : 0 ≤ L0 := by linarith only [hL0,Silver.log_rho_positive]
  obtain ⟨budget,hbn,hbs,hbi⟩ := hfinite xs A B Λ η l r L0 u W β Ct P Q eta κ0 κ1 c0
    (collarCount κ0 κ1 ell u) hB hΛ hη hηδ hlr hL0pos hτ0 hu1 hW hCt.le hQ heta.le hc01 hgap
    (fun j hj => (hradius j hj).2) hA hTarget hPruning hIntegrated hEndpoint
  refine ⟨M,hM,hAS,hTarget,hScore,budget,hbn,?_,?_⟩
  · have hh : 0 ≤ 16*Ct*eta := by positivity
    have hs := mul_le_mul_of_nonneg_right (show P/Cs ≤ C by dsimp only [C]; linarith only [hh,hQ]) hW
    exact hbs.trans hs
  · intro j hj
    have hh : 0 ≤ P/Cs := div_nonneg hP.le hCs.le
    have hs := mul_le_mul_of_nonneg_right (show Q+16*Ct*eta ≤ C by dsimp only [C]; linarith only [hh])
      (mul_nonneg hW (Real.rpow_nonneg hu0.le (-c0)))
    nlinarith only [hbi j hj,hs]

end
end SilverAudit.Transport
