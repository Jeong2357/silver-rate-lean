-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HalfExposureExclusion

namespace SilverAudit.Tiles
open Bands Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 7500000

def bandParentRoots (T : ScheduleTree) (B Λ η l r : ℝ) : Finset (List Bool) := by
  classical
  let S := T.jointGoodVertices (T.effectiveOpenBand B l r) B Λ η
  exact S.filter (fun v => ∃ p ∈ S,∃ b : Bool,v=p++[b])

theorem band_parent_remainder_finite (T : ScheduleTree) (hT : T.Cartesian) (B Λ η l r : ℝ)
    (hB : 0 ≤ B) :
    (∑ v ∈ T.effectiveOpenBand B l r\bandParentRoots T B Λ η l r,T.effectiveWeight B v) ≤
      3*(∑ p ∈ T.jointBadVertices (T.effectiveVertexBand B l r) B Λ η,T.effectiveWeight B p)+
        (∑ v ∈ T.frontierPaths (B+Real.exp r),T.effectiveWeight B v) := by
  classical
  let Bad := T.jointBadVertices (T.effectiveVertexBand B l r) B Λ η
  have hcover : ∀ v ∈ T.effectiveOpenBand B l r\bandParentRoots T B Λ η l r,
      v ∈ Bad ∨ v ∈ T.frontierPaths (B+Real.exp r) ∨ ∃ p ∈ Bad,∃ b : Bool,v=p++[b] := by
    intro v hv
    obtain ⟨hopen,hnot⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨hvband,hvlo⟩ := Finset.mem_filter.mp hopen
    obtain ⟨hvpath,hvB,hvlog⟩ := Finset.mem_filter.mp hvband
    by_cases hgood : T.IsJointGood v B Λ η
    · have hvS : v ∈ T.jointGoodVertices (T.effectiveOpenBand B l r) B Λ η :=
        Finset.mem_filter.mpr ⟨hopen,hgood⟩
      have hvθ : T.vertexValue v ≤ B+Real.exp r := by
        have hh := (Real.log_le_iff_le_exp (sub_pos.mpr hvB)).mp hvlog.2
        linarith
      by_cases hvroot : v=[]
      · subst v
        exact Or.inr (Or.inl (T.frontier_root_mem _ hvθ))
      · obtain ⟨p,b,rfl⟩ := exists_parent_path v hvroot
        have hp := T.parent_priority hT p b hvpath
        have hpB : B<T.vertexValue p := hvB.trans_le hp.2
        have hplo : l<Real.log (T.vertexValue p-B) :=
          hvlo.trans_le (Real.log_le_log (sub_pos.mpr hvB) (sub_le_sub_right hp.2 B))
        by_cases hpband : p ∈ T.effectiveVertexBand B l r
        · by_cases hpgood : T.IsJointGood p B Λ η
          · exact False.elim (hnot (Finset.mem_filter.mpr ⟨hvS,p,
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpband,hplo⟩,hpgood⟩,b,rfl⟩))
          · exact Or.inr (Or.inr ⟨p,Finset.mem_filter.mpr ⟨hpband,hpgood⟩,b,rfl⟩)
        · have hphi : r<Real.log (T.vertexValue p-B) := by
            by_contra hn
            exact hpband (Finset.mem_filter.mpr ⟨hp.1,hpB,hplo.le,le_of_not_gt hn⟩)
          have hpθ : B+Real.exp r<T.vertexValue p := by
            have hh := (Real.lt_log_iff_exp_lt (sub_pos.mpr hpB)).mp hphi
            linarith
          exact Or.inr (Or.inl (T.frontier_child_mem hT _ p b hvpath hpθ hvθ))
    · exact Or.inl (Finset.mem_filter.mpr ⟨hvband,hgood⟩)
  have hh := cartesian_remainder_weight_bound T hT B hB _ Bad _ Bad hcover
  linarith only [hh]

/-- The literal parent must itself lie in the inner half-open good band.
All failures, including bad roots and missing parents, have the source budget. -/
theorem tile_parent_exclusion_lemma (D : CounterexampleRanks) (ξ c1 θ a : ℝ)
    (hξ : 0<ξ) (hc1 : 0<c1) (hc1small : c1<1/16) (hθ : 0<θ) (hθ1 : θ<1) (ha : 0<a) :
    ∃ C : ℝ,0<C ∧ ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ᶠ k in atTop,
      ∀ u : ℝ,u0 ≤ u → (1+3*ξ)*u ≤ (1-θ)*rankX D k →
      let T := cartesianTree (D.sequence.schedules k)
      let B := Real.exp (c1*u)
      let Λ := counterPadding D.sequence k
      let η := u^(-a)
      ∀ l r : ℝ,Real.log (Real.exp (u/4)-B) ≤ l → l ≤ r →
        r ≤ Real.log (Real.exp ((1+2*ξ)*u)-B) →
        (∑ v ∈ T.effectiveOpenBand B l r\bandParentRoots T B Λ η l r,T.effectiveWeight B v) ≤
          C*rankW D k*u^(2*a) := by
  obtain ⟨ell,C0,hell,hC0,u0,hu0,he⟩ := structural_weight_lemma D ξ c1 θ a hξ hc1 hc1small hθ hθ1 ha
  let F := C0+(2*Real.exp (1:ℝ))^Silver.nu
  have hF : 0<F := by dsimp only [F]; positivity
  refine ⟨3*C0+F,by positivity,u0,hu0,?_⟩
  filter_upwards [he,rankHeight_eventually_positive D] with k hk hh
  intro u hu hmargin
  have hu1 : 1 ≤ u := hu0.trans hu
  have hW : 0 ≤ rankW D k := (mul_pos (by positivity) (Real.rpow_pos_of_pos hh _)).le
  have hpow : 1 ≤ u^(2*a) := Real.one_le_rpow hu1 (by positivity)
  dsimp only
  intro l r hl hlr hr
  let T := cartesianTree (D.sequence.schedules k)
  let B := Real.exp (c1*u)
  let Λ := counterPadding D.sequence k
  let η := u^(-a)
  obtain ⟨hbad,hlayers,hrest⟩ := hk u hu hmargin l r hl hlr hr
  have hfront : (∑ v ∈ T.frontierPaths (B+Real.exp r),T.effectiveWeight B v) ≤ F*rankW D k := by
    have hh := hlayers 1 (by norm_num)
    have h1 := Finset.sum_nonneg (fun p (_ : p ∈ T.jointDelayedVertices B Λ η l r ell) => T.effectiveWeight_nonneg B p)
    have h2 := Finset.sum_nonneg (fun p (_ : p ∈ T.bottomLayer B l r 1) => T.effectiveWeight_nonneg B p)
    linarith only [hh,h1,h2]
  have hf := band_parent_remainder_finite T (cartesianTree_valid _) B Λ η l r (Real.exp_nonneg _)
  have hp := le_mul_of_one_le_right (mul_nonneg hF.le hW) hpow
  nlinarith only [hf,hbad,hfront,hp]

end
end SilverAudit.Tiles
