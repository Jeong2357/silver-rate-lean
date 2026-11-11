-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TileParentExclusion

namespace SilverAudit.Tiles
open Bands Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 7500000

/-- The source successor-exclusion estimate on actual counterexample bands.
The parent, descendant and window conditions are exactly the defining
geometric restrictions on the candidate starts. -/
theorem band_half_exposure_exclusion (D : CounterexampleRanks) (ξ c1 θ a : ℝ)
    (hξ : 0<ξ) (hc1 : 0<c1) (hc1small : c1<1/16) (hθ : 0<θ) (hθ1 : θ<1) (ha : 0<a) :
    ∃ L C : ℝ,0<L ∧ 0<C ∧ ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ᶠ k in atTop,
      ∀ u : ℝ,u0 ≤ u → (1+3*ξ)*u ≤ (1-θ)*rankX D k →
      let T := cartesianTree (D.sequence.schedules k)
      let B := Real.exp (c1*u)
      let Λ := counterPadding D.sequence k
      let η := u^(-a)
      ∀ l r lo hi : ℝ,Real.log (Real.exp (u/4)-B) ≤ l → l ≤ r →
        r ≤ Real.log (Real.exp ((1+2*ξ)*u)-B) →
        Real.log (Real.exp (u/4)-B) ≤ lo → lo ≤ hi → hi ≤ Real.log (Real.exp ((1+2*ξ)*u)-B) →
      let Outer := T.jointGoodVertices (T.effectiveVertexBand B lo hi) B Λ η
      ∀ A V : Finset (List Bool),V ⊆ A → V ⊆ bandParentRoots T B Λ η l r →
        (∀ v ∈ V,∀ q : List Bool,q.length ≤ tileDepth u+2 → v++q ∈ Outer) →
        (∀ v ∈ V,lo ≤ Real.log (T.vertexValue v-B)+Real.log Silver.rho/4 ∧
          Real.log (T.vertexValue v-B)+Real.log Silver.rho/2 ≤ hi) →
        (∑ v ∈ halfExposureFailures T Outer A V u B Λ η L,T.effectiveWeight B v) ≤
          C*rankW D k*u^(2*a) := by
  classical
  obtain ⟨L,Cg,hL,hCg,us,hus,hs⟩ := successor_gap_integral_lemma D ξ c1 θ a hξ hc1 hc1small hθ hθ1 ha
  obtain ⟨G,δg,hG,hδg,ug,hug,hg⟩ := effective_gains_lemma D ξ c1 θ hξ hc1 hc1small hθ hθ1
  obtain ⟨δe,hδe,he⟩ := good_edge_shadow_frontier
  obtain ⟨uη,huη⟩ := eventually_atTop.mp
    ((tendsto_rpow_neg_atTop ha).eventually_le_const (lt_min hδg hδe))
  let c := Real.log Silver.rho/8
  have hc : 0<c := div_pos Silver.log_rho_positive (by norm_num)
  let u0 := max us (max ug (max uη (Real.log 2/c1)))
  refine ⟨L,Cg/c,hL,div_pos hCg hc,u0,hus.trans (le_max_left _ _),?_⟩
  filter_upwards [hs,hg] with k hsk hgk
  intro u hu hmargin
  have hlimits := hu
  dsimp only [u0] at hlimits
  simp only [max_le_iff] at hlimits
  obtain ⟨hus',hug',huη',hulog⟩ := hlimits
  have hu1 : 1 ≤ u := hus.trans hus'
  have hu0 : 0<u := by linarith
  let T := cartesianTree (D.sequence.schedules k)
  let B := Real.exp (c1*u)
  let Λ := counterPadding D.sequence k
  let η := u^(-a)
  have hB : 2 ≤ B := by
    have hh := (div_le_iff₀ hc1).mp hulog
    have he := Real.exp_le_exp.mpr (show Real.log 2 ≤ c1*u by nlinarith only [hh])
    rwa [Real.exp_log (by norm_num : (0:ℝ)<2)] at he
  have hΛ : 0 ≤ Λ := by linarith [D.padding_large k]
  have hη : 0 ≤ η := Real.rpow_nonneg hu0.le _
  have hηg : η ≤ δg := (huη u huη').trans (min_le_left _ _)
  have hηe : η ≤ δe := (huη u huη').trans (min_le_right _ _)
  dsimp only
  intro l r lo hi hl hlr hr hlo hlohi hhi A V hVA hVP hdesc hwindow
  let Outer := T.jointGoodVertices (T.effectiveVertexBand B lo hi) B Λ η
  have hNT : ∀ v ∈ Outer,v.all id=false := fun v hv =>
    ((hgk u hug' hmargin η hη hηg lo hi hlo hlohi hhi).1 v hv).1
  have hroot : ∀ v ∈ V,StartGeometry T Outer A u B v := by
    intro v hv
    obtain ⟨hvS,p,hpS,b,hvEq⟩ := Finset.mem_filter.mp (hVP hv)
    have hvgood := (Finset.mem_filter.mp hvS).2.1
    have hpgood := (Finset.mem_filter.mp hpS).2.1
    have hvOuter : v ∈ Outer := by simpa only [List.append_nil] using hdesc v hv [] (by simp)
    refine ⟨hVA hv,hNT v hvOuter,hdesc v hv,?_⟩
    intro y hy
    rw [hvEq] at hvgood hy ⊢
    exact he T p b B Λ η (cartesianTree_valid _) hB hΛ hη hηe hpgood hvgood y hy
  have heligible : ∀ v ∈ V,B<T.vertexValue v := by
    intro v hv
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hVP hv)).1).2.1.1
  have hfinite := half_exposure_exclusion_finite T Outer A V u B Λ η L lo hi hlohi hroot hNT heligible hwindow
  have hgap := hsk u hus' hmargin lo hi hlo hlohi hhi
  have hscore := hfinite.trans hgap
  apply (mul_le_mul_iff_right₀ hc).mp
  change c*(∑ v ∈ halfExposureFailures T Outer A V u B Λ η L,T.effectiveWeight B v) ≤
    c*(Cg/c*rankW D k*u^(2*a))
  have hid : c*(Cg/c*rankW D k*u^(2*a))=Cg*rankW D k*u^(2*a) := by field_simp <;> ring
  rw [hid]
  exact hscore

end
end SilverAudit.Tiles
