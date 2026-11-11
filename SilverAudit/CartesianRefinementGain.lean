-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GoodEdgeShadows

namespace SilverAudit.Bands
open SignedIntervals
noncomputable section
set_option maxHeartbeats 3000000

/-- The positive local gain is paid by the exact refinement/mismatch term of
its actual Cartesian interval, up to the two child padding errors. -/
theorem ScheduleTree.refinement_gain_bound (T : ScheduleTree) (p : List Bool) (B Λ δ : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hh : B < T.vertexValue p) (hδ : 0 ≤ δ)
    (hphi : ∀ v : ℝ,0 ≤ v → ArcCost.phi v ≤ (1+δ)*(v+B)) :
    max (T.splitGain p B Λ) 0 ≤ T.frontierRefinementTerm p B Λ+2*δ := by
  have hroot : (T.descend p).vertexValue []=T.vertexValue p := by simpa using T.descend_value p []
  cases htree : T.descend p with
  | leaf xs => simp only [htree,vertexValue] at hroot; linarith
  | node left q right =>
    have hq : q=T.vertexValue p := by simpa only [htree,vertexValue] using hroot
    have hleft : T.descend (p++[false])=left := by
      rw [← T.descend_append,htree]
      cases left <;> rfl
    have hright : T.descend (p++[true])=right := by
      rw [← T.descend_append,htree]
      cases right <;> rfl
    have hb := split_refinement_gain_bound left.schedule right.schedule q B (terminalPathPadding p Λ) δ
      hB (terminalPathPadding_nonneg p Λ hΛ) (by simpa only [hq] using hh) hδ hphi
    simpa only [splitGain,paddedMass,frontierRefinementTerm,hleft,hright,htree,ScheduleTree.schedule,
      terminalPathPadding_left,terminalPathPadding_right,add_zero,← hq] using hb

/-- Simultaneously charging any actual frontier subset preserves multiplicity
and fits inside the proved literal refinement budget. -/
theorem cartesian_frontier_positive_gain_sum (xs : List ℝ) (active : Finset (List Bool)) (B Λ δ y : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hδ : 0 ≤ δ)
    (hfront : active ⊆ (cartesianTree xs).frontierPaths (B+Real.exp y))
    (hsteps : ∀ p ∈ active,B < (cartesianTree xs).vertexValue p)
    (hphi : ∀ v : ℝ,0 ≤ v → ArcCost.phi v ≤ (1+δ)*(v+B)) :
    (∑ p ∈ active,max ((cartesianTree xs).splitGain p B Λ) 0) ≤
      effectiveRefinementBudget xs.length (fun i => xs[i.val]) B Λ y+2*δ*(active.card : ℝ) := by
  let T := cartesianTree xs
  have hsum := Finset.sum_le_sum (s := active) (fun p hp =>
    T.refinement_gain_bound p B Λ δ hB hΛ (hsteps p hp) hδ hphi)
  have hpartial := Finset.sum_le_sum_of_subset_of_nonneg hfront
    (fun p hp hnot => T.frontierRefinementTerm_nonneg p B Λ hΛ)
  rw [T.frontier_refinement_sum] at hpartial
  have hθ : 0 ≤ B+Real.exp y := by linarith [Real.exp_pos y]
  have hcut := cartesianTree_rank_cut xs (B+Real.exp y) hθ
  change T.thresholdGaps (B+Real.exp y)=_ at hcut
  rw [hcut] at hpartial
  change (∑ p ∈ active,T.frontierRefinementTerm p B Λ) ≤
    effectiveRefinementBudget xs.length (fun i => xs[i.val]) B Λ y at hpartial
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hsum
  nlinarith

end
end SilverAudit.Bands
