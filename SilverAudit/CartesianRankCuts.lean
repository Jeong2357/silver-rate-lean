-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CartesianDescendants

namespace SilverAudit.Bands
open Capacity
noncomputable section
set_option maxHeartbeats 2400000

theorem rankMask_strictThreshold (n : ℕ) (h : Fin n → ℝ) (θ : ℝ) (hθ : 0 ≤ θ) :
    rankMask n h (strictRankCount n h θ)=(fun i => decide (θ<h i)) := by
  funext i
  have hi := strictRankCount_lt_iff n h θ ((rankOrder n h).symm i)
  have hiff : ((rankOrder n h).symm i).val<strictRankCount n h θ ↔ θ<h i := by
    simpa only [rankedValue,Equiv.apply_symm_apply,lt_max_iff,not_lt.mpr hθ,or_false] using hi
  simp only [rankMask,hiff]

/-- The actual sorted-prefix gap list is precisely the threshold pruning of
the actual Cartesian tree of the input schedule. -/
theorem cartesianTree_rank_cut (xs : List ℝ) (θ : ℝ) (hθ : 0 ≤ θ) :
    (cartesianTree xs).thresholdGaps θ=
      cutGapLists xs.length (fun i => xs[i.val])
        (rankMask xs.length (fun i => xs[i.val]) (strictRankCount xs.length (fun i => xs[i.val]) θ)) [] := by
  rw [rankMask_strictThreshold _ _ θ hθ]
  exact cartesianTree_threshold_cut xs θ hθ

theorem cartesianTree_threshold_gap_count (xs : List ℝ) (θ : ℝ) (hθ : 0 ≤ θ) :
    ((cartesianTree xs).thresholdGaps θ).length=strictRankCount xs.length (fun i => xs[i.val]) θ+1 := by
  rw [cartesianTree_rank_cut xs θ hθ,cutGapLists_length,
    rankMask_selected_length _ _ _ (strictRankCount_le _ _ _)]

def ScheduleTree.thresholdVertices (T : ScheduleTree) (θ : ℝ) : Finset (List Bool) :=
  T.vertexPaths.filter (fun p => θ<T.vertexValue p)

/-- Threshold selection is an ancestor-closed pruning of the constructed tree. -/
theorem ScheduleTree.thresholdVertices_parent (T : ScheduleTree) (hT : T.Cartesian) (θ : ℝ)
    (p : List Bool) (b : Bool) (hchild : p++[b] ∈ T.thresholdVertices θ) :
    p ∈ T.thresholdVertices θ := by
  obtain ⟨hc,hpriority⟩ := (Finset.mem_filter.mp hchild)
  have hp := T.parent_priority hT p b hc
  exact Finset.mem_filter.mpr ⟨hp.1,hpriority.trans_le hp.2⟩

end
end SilverAudit.Bands
