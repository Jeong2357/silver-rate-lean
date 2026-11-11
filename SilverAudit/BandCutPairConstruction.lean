-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CutParityPaddedBound

namespace SilverAudit.Tiles
open Bands SignedIntervals Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 6500000

structure VisibleTilePair (T : ScheduleTree) (Outer A : Finset (List Bool))
    (u B Λ η L y : ℝ) (I J : CutBlock) : Prop where
  selected : I.gap ∈ A
  descendants : ∀ b : List Bool,b.length ≤ tileDepth u+2 → I.gap++b ∈ Outer
  neighbor : J.gap ∈ Outer
  neighbor_left : J.gap++[false] ∈ Outer
  neighbor_right : J.gap++[true] ∈ Outer
  noncancelling : ¬T.Cancels J.gap η
  chronological : ImmediateFollowing T (B+Real.exp y) I.gap J.gap
  visible : |Real.log (T.vertexValue J.gap-B)-y| ≤ L
  window : Real.log (T.vertexValue I.gap-B)+Real.log Silver.rho/4 ≤ y ∧
    y ≤ Real.log (T.vertexValue I.gap-B)+Real.log Silver.rho/2

/-- Uniform cut construction on the actual counterexample bands. Its
local complete/shallow interfaces, exceptional set, approximation bound
and error assumption are all supplied by earlier proved source lemmas. -/
theorem band_cut_pair_construction (D : CounterexampleRanks) (ξ c1 θ a L : ℝ)
    (hξ : 0<ξ) (hc1 : 0<c1) (hc1small : c1<1/16) (hθ : 0<θ) (hθ1 : θ<1)
    (ha : 0<a) (ha2 : 2*a<1) :
    ∃ γ β Ct Cfb F cstar : ℝ,0<γ ∧ γ<a/4 ∧ β<1 ∧ 0<Ct ∧ 0<Cfb ∧ 0<F ∧ 0<cstar ∧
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
        (∑ v ∈ S\M,T.effectiveWeight B v*(drawdown (T.descend v).schedule/T.vertexValue (followingExterior v))) ≤ Ct*rankW D k ∧
        ∀ y : ℝ,adjacentPositiveScore (VisibleTilePair T Outer (S\M) u B Λ η L y)
          (pairScore T u Λ Cfb cstar) (cutBlocks T (B+Real.exp y)) ≤
          4*max (effectiveRankLog (D.sequence.schedules k).length (fun i => (D.sequence.schedules k)[i.val]) B Λ y-Real.log Λ) 0+
            4*(F/u)*((effectiveRankCount (D.sequence.schedules k).length (fun i => (D.sequence.schedules k)[i.val]) B y : ℝ)+1) := by
  obtain ⟨γ,β,Ct,cstar,hγ,hγa,hβ,hCt,hcstar,ut,hut,ht⟩ :=
    band_complete_construction D ξ c1 θ a L hξ hc1 hc1small hθ hθ1 ha ha2
  obtain ⟨Cfb,us,hCfb,hus,hs⟩ := band_shallow_extension D ξ c1 θ a hξ hc1 hc1small hθ hθ1 ha
  obtain ⟨F,hF,uf,huf,hf⟩ := uniform_band_conditions D (1/8) (1+3*ξ) c1 θ hc1
    (by linarith) (by linarith) hθ hθ1
  let u0 := max ut (max us uf)
  refine ⟨γ,β,Ct,Cfb,F,cstar,hγ,hγa,hβ,hCt,hCfb,hF,hcstar,u0,hut.trans (le_max_left _ _),?_⟩
  filter_upwards [ht,hs,hf] with k htk hsk hfk
  intro u hu hmargin
  have hut' : ut ≤ u := (le_max_left _ _).trans hu
  have hus' : us ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans hu
  have huf' : uf ≤ u := ((le_max_right _ _).trans (le_max_right _ _)).trans hu
  have hu0 : 0<u := lt_of_lt_of_le (by norm_num) (hut.trans hut')
  obtain ⟨hB,hphi,hscales⟩ := hfk.2.2.2 u huf' hmargin
  dsimp only
  intro l r lo hi hl hlr hr hlo hlohi hhi
  obtain ⟨M,hM,hMw,hcomplete,hdebt⟩ := htk u hut' hmargin l r lo hi hl hlr hr hlo hlohi hhi
  let T := cartesianTree (D.sequence.schedules k)
  let B := Real.exp (c1*u)
  let Λ := counterPadding D.sequence k
  let η := u^(-a)
  let Outer := T.jointGoodVertices (T.effectiveVertexBand B lo hi) B Λ η
  let S := T.jointGoodVertices (T.effectiveOpenBand B l r) B Λ η
  refine ⟨M,hM,hMw,hdebt,?_⟩
  intro y
  have hlocal : ∀ I ∈ cutBlocks T (B+Real.exp y),∀ J ∈ cutBlocks T (B+Real.exp y),
      VisibleTilePair T Outer (S\M) u B Λ η L y I J → LocalPair T u Λ Cfb cstar I J := by
    intro I hI J hJ hv
    have hcomp := hcomplete I.gap hv.selected J.gap hv.descendants hv.neighbor hv.neighbor_left
      hv.neighbor_right y hv.chronological hv.visible
    rw [cutBlocks_following _ _ I hI] at hcomp
    have hshallow := hsk u hus' hmargin lo hi hlo hlohi hhi J.gap hv.neighbor hv.neighbor_left
      hv.neighbor_right hv.noncancelling ((cartesianTree (D.sequence.schedules k)).vertexValue J.pivot)
      (hB.trans_lt (lt_trans (by linarith [Real.exp_pos y]) (cutBlocks_pivots_above _ _ J hJ)))
    exact ⟨hcomp,hshallow⟩
  have hh := actual_cut_pairs_padded_bound (D.sequence.schedules k) (Real.exp (c1*u)) u
    (counterPadding D.sequence k) Cfb cstar (F/u) y hB (by linarith [D.padding_large k])
    (div_nonneg hF.le hu0.le) hphi _ hlocal hfk.2.2.1
  exact hh

end
end SilverAudit.Tiles
