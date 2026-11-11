-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.VisibleSelectionMonotonicity

namespace SilverAudit.Tiles
open Bands SignedIntervals Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 7500000

/-- Actual-band positive tile-score budget for every retained set whose
visible-successor exposure occupies at least half of each source window.
All analytic constants and all local constructions are derived uniformly. -/
theorem band_exposed_tile_score (D : CounterexampleRanks) (ξ c1 θ a L : ℝ)
    (hξ : 0<ξ) (hc1 : 0<c1) (hc1small : c1<1/16) (hθ : 0<θ) (hθ1 : θ<1)
    (ha : 0<a) (ha2 : 2*a<1) (hL : 0 ≤ L) :
    ∃ γ β Ct C cstar : ℝ,0<γ ∧ γ<a/4 ∧ β<1 ∧ 0<Ct ∧ 0<C ∧ 0<cstar ∧
      ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ᶠ k in atTop,
      ∀ u : ℝ,u0 ≤ u → (1+3*ξ)*u ≤ (1-θ)*rankX D k →
      let T := cartesianTree (D.sequence.schedules k)
      let B := Real.exp (c1*u)
      let Λ := counterPadding D.sequence k
      let η := u^(-a)
      ∀ l r lo hi : ℝ,Real.log (Real.exp (u/4)-B) ≤ l → l ≤ r →
        r ≤ Real.log (Real.exp ((1+2*ξ)*u)-B) →
        Real.log (Real.exp (u/4)-B) ≤ lo → lo ≤ hi → hi ≤ Real.log (Real.exp ((1+2*ξ)*u)-B) →
      let Outer := T.jointGoodVertices (T.effectiveVertexBand B lo hi) B Λ η
      let S := T.jointGoodVertices (T.effectiveOpenBand B l r) B Λ η
      ∃ M : Finset (List Bool),M ⊆ S ∧ (∑ v ∈ M,T.effectiveWeight B v) ≤ Ct*rankW D k*u^β ∧
        ∀ A : Finset (List Bool),A ⊆ S\M →
          (∀ v ∈ A,lo ≤ Real.log (T.vertexValue v-B)+Real.log Silver.rho/4 ∧
            Real.log (T.vertexValue v-B)+Real.log Silver.rho/2 ≤ hi ∧
            Real.log Silver.rho/8 ≤ volume.real (visibleStartSet T Outer (S\M) u B Λ η L v)) →
          (∑ v ∈ A,T.effectiveWeight B v*max (completeScore T v (tileDepth u) Λ cstar) 0) ≤ C*rankW D k := by
  classical
  obtain ⟨γ,β,Ct,Cfb,cstar,CI,hγ,hγa,hβ,hCt,hCfb,hcstar,hCI,ut,hut,ht⟩ :=
    band_cut_pair_integral D ξ c1 θ a L hξ hc1 hc1small hθ hθ1 ha ha2
  obtain ⟨P,hP,up,hup,hp⟩ := uniform_band_budgets D ξ c1 θ hξ hc1 hc1small hθ hθ1
  obtain ⟨G,δg,hG,hδg,ug,hug,hg⟩ := effective_gains_lemma D ξ c1 θ hξ hc1 hc1small hθ hθ1
  obtain ⟨δe,hδe,hfinite⟩ := exposed_tile_score_budget
  obtain ⟨uη,huη⟩ := eventually_atTop.mp
    ((tendsto_rpow_neg_atTop ha).eventually_le_const (lt_min hδg hδe))
  let C0 := shadowMass Silver.nu (Real.log Silver.rho/4) (Real.log Silver.rho/2)
  let C1 := shadowMass Silver.nu (-L) L
  let c := Real.log Silver.rho/8
  let N := CI+8*C0*Ct+C0*Cfb*P+9*Cfb*C1*G
  let C := N/c
  have hC0 : 0<C0 := shadowMass_positive _ _ _ Silver.nu_positive (by linarith [Silver.log_rho_positive])
  have hC1 : 0 ≤ C1 := shadowMass_nonneg _ _ _ Silver.nu_positive (by linarith)
  have hc : 0<c := div_pos Silver.log_rho_positive (by norm_num)
  have hN : 0<N := by dsimp only [N]; positivity
  have hC : 0<C := div_pos hN hc
  let u0 := max ut (max up (max ug uη))
  refine ⟨γ,β,Ct,C,cstar,hγ,hγa,hβ,hCt,hC,hcstar,u0,hut.trans (le_max_left _ _),?_⟩
  filter_upwards [ht,hp,hg] with k htk hpk hgk
  intro u hu hmargin
  have hut' : ut ≤ u := (le_max_left _ _).trans hu
  have hup' : up ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans hu
  have hug' : ug ≤ u := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hu
  have huη' : uη ≤ u := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hu
  have hu1 : 1 ≤ u := hut.trans hut'
  have hu0 : 0<u := by linarith
  have hηg : u^(-a) ≤ δg := (huη u huη').trans (min_le_left _ _)
  have hηe : u^(-a) ≤ δe := (huη u huη').trans (min_le_right _ _)
  have hη : 0 ≤ u^(-a) := Real.rpow_nonneg hu0.le _
  have hbudget := hpk u hup' hmargin
  dsimp only
  intro l r lo hi hl hlr hr hlo hlohi hhi
  obtain ⟨M,hM,hMw,hDebt,hIntegral⟩ := htk u hut' hmargin l r lo hi hl hlr hr hlo hlohi hhi
  refine ⟨M,hM,hMw,?_⟩
  intro A hsub hhalf
  let xs := D.sequence.schedules k
  let T := cartesianTree xs
  let B := Real.exp (c1*u)
  let Λ := counterPadding D.sequence k
  let η := u^(-a)
  let W := rankW D k
  let Outer := T.jointGoodVertices (T.effectiveVertexBand B lo hi) B Λ η
  let S := T.jointGoodVertices (T.effectiveOpenBand B l r) B Λ η
  have hT : T.Cartesian := cartesianTree_valid xs
  have hA : ∀ v ∈ A,B<T.vertexValue v := by
    intro v hv
    have hs : v ∈ S := (Finset.mem_sdiff.mp (hsub hv)).1
    exact (Finset.mem_filter.mp hs).2.1.1
  have hOuter : ∀ v ∈ Outer,T.IsGood v B Λ η := fun v hv => (Finset.mem_filter.mp hv).2.1
  have hclosed : A ⊆ T.effectiveVertexBand B l r := by
    intro v hv
    have hs : v ∈ S := (Finset.mem_sdiff.mp (hsub hv)).1
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1
  have hBL : B<Real.exp (u/8) := Real.exp_lt_exp.mpr (by nlinarith)
  have hlow : Real.log (Real.exp (u/8)-B) ≤ l :=
    (Real.log_le_log (sub_pos.mpr hBL) (sub_le_sub_right (Real.exp_le_exp.mpr (by linarith)) B)).trans hl
  have hhigh : r ≤ Real.log (Real.exp ((1+3*ξ)*u)-B) := hr.trans
    (Real.log_le_log (by
      have he := Real.exp_le_exp.mpr (show u/8 ≤ (1+2*ξ)*u by nlinarith)
      linarith) (sub_le_sub_right (Real.exp_le_exp.mpr (by nlinarith)) B))
  have hWeight0 := effective_band_weight_budget xs (u/8) ((1+3*ξ)*u) B Λ W u P l r
    (Real.exp_pos _) (by nlinarith) hBL hlow hhigh hbudget.full
  have hWeight : (∑ v ∈ A,T.effectiveWeight B v) ≤ P*W*u :=
    (Finset.sum_le_sum_of_subset_of_nonneg hclosed (fun v hv hn => T.effectiveWeight_nonneg B v)).trans hWeight0
  have hDebtA : (∑ v ∈ A,T.effectiveWeight B v*(drawdown (T.descend v).schedule/T.vertexValue (followingExterior v))) ≤ Ct*W :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v hv hn =>
      mul_nonneg (T.effectiveWeight_nonneg B v) (div_nonneg (drawdown_nonneg _) (cartesian_vertex_nonneg T hT _)))).trans hDebt
  have hGain := (hgk u hug' hmargin η hη hηg lo hi hlo hlohi hhi).2.1
  have hExposure : ∀ v ∈ A,c*T.effectiveWeight B v ≤ visibleExposureMass T Outer A u B Λ η L lo hi v := by
    intro v hv
    obtain ⟨hvl,hvr,hvm⟩ := hhalf v hv
    apply visibleExposureMass_lower T Outer A u B Λ η L lo hi v hlohi (hA v hv) hvl hvr
    rw [visibleStartSet_selection_eq T Outer A (S\M) u B Λ η L v hv (hsub hv)]
    exact hvm
  have hIA := (visible_pair_integral_mono T Outer A (S\M) u B Λ η L Cfb cstar lo hi hlohi hsub).trans hIntegral
  have hscore := hfinite T Outer A u B Λ η L Cfb cstar lo hi W P Ct G CI hT hu0 hbudget.pad_large
    (by linarith [D.padding_large k]) hη hηe hL hCfb.le hlohi hA hOuter hExposure hWeight hDebtA hGain hIA
  change c*(∑ v ∈ A,T.effectiveWeight B v*max (completeScore T v (tileDepth u) Λ cstar) 0) ≤ N*W at hscore
  apply (mul_le_mul_iff_right₀ hc).mp
  change c*(∑ v ∈ A,T.effectiveWeight B v*max (completeScore T v (tileDepth u) Λ cstar) 0) ≤ c*(N/c*W)
  have hid : c*(N/c*W)=N*W := by field_simp <;> ring
  rw [hid]
  nlinarith only [hscore]

end
end SilverAudit.Tiles
