-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GapExceptionSets

namespace SilverAudit.Tiles
open Bands Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 7000000

theorem gap_exception_weight_finite (T : ScheduleTree) (B Λ η l r ell : ℝ) :
    (∑ p ∈ successorExceptions T B Λ η l r ell,T.effectiveWeight B p) ≤
      (∑ p ∈ T.jointBadVertices (T.effectiveVertexBand B l r) B Λ η,T.effectiveWeight B p)+
      (∑ p ∈ T.jointDelayedVertices B Λ η l r ell,T.effectiveWeight B p)+
      (∑ p ∈ T.bottomLayer B l r ell,T.effectiveWeight B p)+
      (∑ p ∈ T.closeBadChildParents B Λ η l r ell,T.effectiveWeight B p)+
      (∑ p ∈ T.cancellationVertices B Λ η l r,T.effectiveWeight B p) := by
  let bad := T.jointBadVertices (T.effectiveVertexBand B l r) B Λ η
  let delayed := T.jointDelayedVertices B Λ η l r ell
  let bottom := T.bottomLayer B l r ell
  let close := T.closeBadChildParents B Λ η l r ell
  let cancel := T.cancellationVertices B Λ η l r
  have h1 := sum_union_le_nonneg bad delayed (T.effectiveWeight B) (T.effectiveWeight_nonneg B)
  have h2 := sum_union_le_nonneg (bad∪delayed) bottom (T.effectiveWeight B) (T.effectiveWeight_nonneg B)
  have h3 := sum_union_le_nonneg ((bad∪delayed)∪bottom) close (T.effectiveWeight B) (T.effectiveWeight_nonneg B)
  have h4 := sum_union_le_nonneg (((bad∪delayed)∪bottom)∪close) cancel (T.effectiveWeight B) (T.effectiveWeight_nonneg B)
  change (∑ p ∈ (((bad∪delayed)∪bottom)∪close)∪cancel,T.effectiveWeight B p) ≤ _
  linarith only [h1,h2,h3,h4]

/-- All bad birth parents and bad visible successor roots have the
source O(W u^(2a)) weight bound, from the proved structural and
cancellation lemmas on the same actual counterexample bands. -/
theorem gap_exception_weight_lemma (D : CounterexampleRanks) (ξ c1 θ a : ℝ)
    (hξ : 0<ξ) (hc1 : 0<c1) (hc1small : c1<1/16) (hθ : 0<θ) (hθ1 : θ<1) (ha : 0<a) :
    ∃ ell C : ℝ,0<ell ∧ 0<C ∧ ∃ u0 : ℝ,1 ≤ u0 ∧ ∀ᶠ k in atTop,
      ∀ u : ℝ,u0 ≤ u → (1+3*ξ)*u ≤ (1-θ)*rankX D k →
      let T := cartesianTree (D.sequence.schedules k)
      let B := Real.exp (c1*u)
      let Λ := counterPadding D.sequence k
      let η := u^(-a)
      ∀ l r : ℝ,Real.log (Real.exp (u/4)-B) ≤ l → l ≤ r →
        r ≤ Real.log (Real.exp ((1+2*ξ)*u)-B) →
        (∑ p ∈ birthExceptions T B Λ η l r ell,T.effectiveWeight B p) ≤ C*rankW D k*u^(2*a) ∧
        (∑ p ∈ successorExceptions T B Λ η l r ell,T.effectiveWeight B p) ≤ C*rankW D k*u^(2*a) := by
  obtain ⟨ell,Cs,hell,hCs,us,hus,hs⟩ := structural_weight_lemma D ξ c1 θ a hξ hc1 hc1small hθ hθ1 ha
  obtain ⟨Cc,hCc,uc,huc,hc⟩ := cancellation_weight_lemma D ξ c1 θ a hξ hc1 hc1small hθ hθ1 ha
  let Aell := (2*Real.exp ell)^Silver.nu
  let C := 3*Cs+Aell+Cc+1
  have hAell : 0<Aell := Real.rpow_pos_of_pos (by positivity) _
  have hC : 0<C := by dsimp only [C]; positivity
  let u0 := max us uc
  refine ⟨ell,C,hell,hC,u0,hus.trans (le_max_left _ _),?_⟩
  filter_upwards [hs,hc,rankHeight_eventually_positive D] with k hsk hck hh
  intro u hu hmargin
  have hus' : us ≤ u := (le_max_left _ _).trans hu
  have huc' : uc ≤ u := (le_max_right _ _).trans hu
  have hu1 : 1 ≤ u := hus.trans hus'
  have hW : 0<rankW D k := mul_pos (by positivity) (Real.rpow_pos_of_pos hh _)
  have hpow : 1 ≤ u^(2*a) := Real.one_le_rpow hu1 (by linarith)
  dsimp only
  intro l r hl hlr hr
  obtain ⟨hbad,hlayers,hclose,hparent⟩ := hsk u hus' hmargin l r hl hlr hr
  have hlayer := hlayers ell hell
  have hcancel := hck u huc' hmargin l r hl hlr hr
  let T := cartesianTree (D.sequence.schedules k)
  let B := Real.exp (c1*u)
  let Λ := counterPadding D.sequence k
  let η := u^(-a)
  let W := rankW D k
  have hfrontier : 0 ≤ ∑ p ∈ T.frontierPaths (B+Real.exp r),T.effectiveWeight B p :=
    Finset.sum_nonneg (fun p hp => T.effectiveWeight_nonneg B p)
  have hsmall : (Cs+Aell)*W ≤ (Cs+Aell)*W*u^(2*a) :=
    le_mul_of_one_le_right (mul_nonneg (by positivity : 0 ≤ Cs+Aell) hW.le) hpow
  have hfinite := gap_exception_weight_finite T B Λ η l r ell
  have hsum : (∑ p ∈ successorExceptions T B Λ η l r ell,T.effectiveWeight B p) ≤ C*W*u^(2*a) := by
    dsimp only [C]
    change (∑ p ∈ T.jointDelayedVertices B Λ η l r ell,T.effectiveWeight B p)+
      (∑ p ∈ T.frontierPaths (B+Real.exp r),T.effectiveWeight B p)+
      (∑ p ∈ T.bottomLayer B l r ell,T.effectiveWeight B p) ≤ (Cs+Aell)*W at hlayer
    have hWp : 0 ≤ W*u^(2*a) := mul_nonneg hW.le (Real.rpow_nonneg (by linarith : 0 ≤ u) _)
    nlinarith only [hfinite,hbad,hlayer,hfrontier,hclose,hcancel,hsmall,hWp]
  have hsub : birthExceptions T B Λ η l r ell ⊆ successorExceptions T B Λ η l r ell :=
    fun p hp => Finset.mem_union_left _ (Finset.mem_union_left _ hp)
  exact ⟨(Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp hn => T.effectiveWeight_nonneg B p)).trans hsum,hsum⟩

end
end SilverAudit.Tiles
