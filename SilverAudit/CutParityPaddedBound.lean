-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ActualCutCostIdentity

namespace SilverAudit.Tiles
open Bands Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 6200000

theorem strictRankMask_eq (n : ℕ) (h : Fin n → ℝ) (θ : ℝ) (hθ : 0 ≤ θ) :
    rankMask n h (strictRankCount n h θ)=(fun i => decide (θ<h i)) := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [rankMask,decide_eq_true_eq]
  rw [strictRankCount_lt_iff]
  simp only [rankedValue,Equiv.apply_symm_apply]
  constructor
  · intro hh
    rcases lt_max_iff.mp hh with hh | hh
    · exact hh
    · exact False.elim (not_lt_of_ge hθ hh)
  · intro hh
    exact lt_max_of_lt_left hh

theorem threshold_phi_log_padded (n : ℕ) (h : Fin n → ℝ) (B Λ δ y : ℝ)
    (hB : 2 ≤ B) (hΛ : 1 ≤ Λ) (hδ : 0 ≤ δ)
    (hphi : ∀ s : ℝ,0 ≤ s → ArcCost.phi s ≤ (1+δ)*(s+B)) :
    Real.log (cutPhiCost n h (fun i => decide (B+Real.exp y<h i)) Λ) ≤
      effectiveRankLog n h B Λ y+δ*((effectiveRankCount n h B y : ℝ)+1) := by
  let mask : Fin n → Bool := fun i => decide (B+Real.exp y<h i)
  have hselected : ∀ i,mask i=true → B<h i := by
    intro i hi
    have hh : B+Real.exp y<h i := of_decide_eq_true hi
    linarith [Real.exp_pos y]
  have helig : Eligible n h mask := fun i hi => hB.trans_lt (hselected i hi)
  have hpos := cutPhiCost_positive n h mask helig Λ hΛ
  have hbound := cutPhiCost_padded_bound n h mask B Λ δ hB (by linarith) hδ hselected hphi
  have hlog := Real.log_le_log hpos hbound
  have hδ1 : 0<1+δ := by linarith
  rw [Real.log_mul (pow_ne_zero _ hδ1.ne') (Real.exp_ne_zero _),Real.log_pow,Real.log_exp] at hlog
  have hlogδ := Real.log_le_sub_one_of_pos hδ1
  have hm := mul_le_mul_of_nonneg_left hlogδ
    (Nat.cast_nonneg ((selectedSteps n h mask).length+1) : (0:ℝ) ≤ ((selectedSteps n h mask).length+1 : ℕ))
  have hmask : mask=rankMask n h (effectiveRankCount n h B y) :=
    (strictRankMask_eq n h (B+Real.exp y) (by linarith [Real.exp_pos y])).symm
  have hlen : (selectedSteps n h mask).length=effectiveRankCount n h B y := by
    rw [hmask]
    exact rankMask_selected_length n _ h (strictRankCount_le n h _)
  rw [hlen] at hlog hm
  have hcost : cutLog n h mask B Λ=effectiveRankLog n h B Λ y := by rw [hmask]; rfl
  rw [hcost] at hlog
  push_cast at hlog hm
  nlinarith only [hlog,hm]

theorem actualCutCost_log_padded (xs : List ℝ) (B Λ δ y : ℝ)
    (hB : 2 ≤ B) (hΛ : 1 ≤ Λ) (hδ : 0 ≤ δ)
    (hphi : ∀ s : ℝ,0 ≤ s → ArcCost.phi s ≤ (1+δ)*(s+B)) :
    Real.log (actualCutCost (cartesianTree xs) (B+Real.exp y) Λ) ≤
      effectiveRankLog xs.length (fun i => xs[i.val]) B Λ y+
        δ*((effectiveRankCount xs.length (fun i => xs[i.val]) B y : ℝ)+1) := by
  rw [cartesian_actualCutCost xs _ Λ (by linarith [Real.exp_pos y])]
  exact threshold_phi_log_padded _ _ B Λ δ y hB hΛ hδ hphi

theorem positive_part_cost_bound (Q F Λ error : ℝ) (he : 0 ≤ error)
    (h : Real.log Q ≤ F+error) :
    max (Real.log Q-Real.log Λ) 0 ≤ max (F-Real.log Λ) 0+error := by
  apply max_le
  · linarith only [h,le_max_left (F-Real.log Λ) 0]
  · linarith only [he,le_max_right (F-Real.log Λ) 0]

/-- Cut score integrands are controlled by the already proved padded
rank logarithm plus its exact number-of-gaps approximation overhead. -/
theorem actual_cut_pairs_padded_bound (xs : List ℝ) (B u Λ C cstar δ y : ℝ)
    (hB : 2 ≤ B) (hΛ : 2 ≤ Λ) (hδ : 0 ≤ δ)
    (hphi : ∀ s : ℝ,0 ≤ s → ArcCost.phi s ≤ (1+δ)*(s+B))
    (keep : CutBlock → CutBlock → Prop)
    (hlocal : ∀ I ∈ cutBlocks (cartesianTree xs) (B+Real.exp y),
      ∀ J ∈ cutBlocks (cartesianTree xs) (B+Real.exp y),
      keep I J → LocalPair (cartesianTree xs) u Λ C cstar I J)
    (herror : Problem.worstCase xs ≤ ENNReal.ofReal (1/(2*Λ))) :
    adjacentPositiveScore keep (pairScore (cartesianTree xs) u Λ C cstar)
      (cutBlocks (cartesianTree xs) (B+Real.exp y)) ≤
      4*max (effectiveRankLog xs.length (fun i => xs[i.val]) B Λ y-Real.log Λ) 0+
        4*δ*((effectiveRankCount xs.length (fun i => xs[i.val]) B y : ℝ)+1) := by
  have he : Problem.worstCase (cartesianTree xs).schedule ≤ ENNReal.ofReal (1/(2*Λ)) := by
    rwa [cartesianTree_schedule]
  have hcut := actual_cut_all_pairs_bound (cartesianTree xs) (B+Real.exp y) u Λ C cstar
    (by linarith [Real.exp_pos y]) hΛ keep hlocal he
  have hlog := actualCutCost_log_padded xs B Λ δ y hB (by linarith) hδ hphi
  have hp := positive_part_cost_bound _ _ Λ _ (mul_nonneg hδ (by positivity)) hlog
  nlinarith only [hcut,hp]

end
end SilverAudit.Tiles
