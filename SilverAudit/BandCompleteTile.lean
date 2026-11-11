-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CompleteTileResult

namespace SilverAudit.Tiles
open Silver Bands SignedIntervals Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 6500000

/-- Actual counterexample-band complete interpolation. The exceptional
set and power estimates are constructed by the proved exterior-target
lemma; all local scales, high beta bounds and negative-mass conditions
are then discharged for the literal following chronological cut gap. -/
theorem band_complete_construction (D : CounterexampleRanks) (ξ c1 θ a L : ℝ)
    (hξ : 0<ξ) (hc1 : 0<c1) (hc1small : c1<1/16) (hθ : 0<θ) (hθ1 : θ<1)
    (ha : 0<a) (ha2 : 2*a<1) :
    ∃ γ β C cstar : ℝ,0<γ ∧ γ<a/4 ∧ β<1 ∧ 0<C ∧ 0<cstar ∧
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
          ∃ M : Finset (List Bool),M ⊆ S ∧ (∑ v ∈ M,T.effectiveWeight B v) ≤ C*rankW D k*u^β ∧
            (∀ v ∈ S\M,∀ z : List Bool,
              (∀ b : List Bool,b.length ≤ tileDepth u+2 → v++b ∈ Outer) →
              z ∈ Outer → z++[false] ∈ Outer → z++[true] ∈ Outer →
              ∀ y : ℝ,ImmediateFollowing T (B+Real.exp y) v z → |Real.log (T.vertexValue z-B)-y| ≤ L →
                CompleteResult T v z (followingExterior v) u Λ cstar) ∧
            (∑ v ∈ S\M,T.effectiveWeight B v*(drawdown (T.descend v).schedule/T.vertexValue (followingExterior v))) ≤ C*rankW D k := by
  classical
  obtain ⟨γ,β,C,hγ,hγa,hβ,hC,uE,huE,hext⟩ := exterior_targets_open_lemma D ξ c1 θ a hξ hc1 hc1small hθ hθ1 ha ha2
  obtain ⟨cstar,hcstar,hconstruction⟩ := log_depth_complete_result
  obtain ⟨δ,uC,hδ,huC,hbuild⟩ := hconstruction L C a γ hC hγ.le (by linarith)
  obtain ⟨uS,huS,hscales⟩ := band_good_scale_data D ξ c1 θ a δ hξ hc1 hc1small hθ hθ1 ha hδ
  let u0 := max uE (max uC uS)
  refine ⟨γ,β,C,cstar,hγ,hγa,hβ,hC,hcstar,u0,huE.trans (le_max_left _ _),?_⟩
  filter_upwards [hext,hscales] with k hk hs
  intro u hu hmargin
  have huE' : uE ≤ u := (le_max_left _ _).trans hu
  have huC' : uC ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans hu
  have huS' : uS ≤ u := ((le_max_right _ _).trans (le_max_right _ _)).trans hu
  have huone : 1 ≤ u := huE.trans huE'
  have hu0 : 0<u := by linarith
  let T := cartesianTree (D.sequence.schedules k)
  let B := Real.exp (c1*u)
  let Λ := counterPadding D.sequence k
  let η := u^(-a)
  have hscale := hs u huS' hmargin
  have hB : 2 ≤ B := hscale.1
  have hηδ : η ≤ δ := hscale.2.1
  have hΛ : 0 ≤ Λ := by linarith [D.padding_large k]
  have hη : 0 ≤ η := Real.rpow_nonneg hu0.le _
  dsimp only
  intro l r lo hi hl hlr hr hlo hlohi hhi
  let Outer := T.jointGoodVertices (T.effectiveVertexBand B lo hi) B Λ η
  let S := T.jointGoodVertices (T.effectiveOpenBand B l r) B Λ η
  obtain ⟨M,hMsub,hMw,hprops,hdebt⟩ := hk u huE' hmargin l r hl hlr hr
  refine ⟨M,hMsub,hMw,?_,hdebt⟩
  intro v hv z hselected hz hzL hzR y hnext hvis
  obtain ⟨j,hline,hpband,hgoodline,hratio,hnegative⟩ := hprops v hv
  let p := followingExterior v
  have hpgood : T.IsJointGood p B Λ η := by
    simpa only [exteriorLine] using hgoodline 0 (by omega)
  have hpclosed : p ∈ T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η :=
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpband).1,hpgood⟩
  have hpdata := hscale.2.2 l r hl hlr hr p hpclosed
  have houter (q : List Bool) (hq : q ∈ Outer) := hscale.2.2 lo hi hlo hlohi hhi q hq
  have hvOuter : v ∈ Outer := by simpa only [List.append_nil] using hselected [] (by simp)
  have hvdata := houter v hvOuter
  have hzdata := houter z hz
  have hzLdata := houter (z++[false]) hzL
  have hzRdata := houter (z++[true]) hzR
  have hallgood : ∀ b : List Bool,b.length ≤ tileDepth u+2 → T.IsGood (v++b) B Λ η := by
    intro b hb
    exact (Finset.mem_filter.mp (hselected b hb)).2.1
  have hallpad : ∀ b : List Bool,b.length ≤ tileDepth u+2 → B/(T.vertexValue (v++b)-B) ≤ η := by
    intro b hb
    exact (houter (v++b) (hselected b hb)).2.2.1
  have hzgood := (Finset.mem_filter.mp hz).2.1
  have hzLgood := (Finset.mem_filter.mp hzL).2.1
  have hzRgood := (Finset.mem_filter.mp hzR).2.1
  have geom := completeGeometry_of_cut T (cartesianTree_valid _) v z p (tileDepth u) j B Λ η y L
    (by linarith) hvdata.1 hallgood hallpad hline hnext hpgood hzgood hzLgood hzRgood
    hpdata.2.1 hzdata.2.1 hpdata.2.2.1 hzdata.2.2.1 hzLdata.2.2.1 hzRdata.2.2.1 hvis
  have hvgood : T.IsGood v B Λ η := by simpa only [List.append_nil] using hallgood [] (by simp)
  have hvpos : 0<T.vertexValue v := by linarith [hvgood.1]
  have htarget : T.vertexValue p ≤ C*u^γ*T.vertexValue v := (div_le_iff₀ hvpos).mp hratio
  exact hbuild T v z p u B Λ η huC' hB hΛ hη hηδ geom htarget hnegative

end
end SilverAudit.Tiles
