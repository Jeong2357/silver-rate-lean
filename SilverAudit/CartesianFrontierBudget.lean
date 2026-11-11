-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CartesianFrontier

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 2800000

/-- A child just below the cut whose parent is above the cut is an actual
frontier root; the Cartesian ancestor priorities establish this literally. -/
theorem ScheduleTree.frontier_child_mem (T : ScheduleTree) (hT : T.Cartesian) (θ : ℝ)
    (p : List Bool) (b : Bool) (hc : p++[b] ∈ T.vertexPaths)
    (hpθ : θ<T.vertexValue p) (hvθ : T.vertexValue (p++[b]) ≤ θ) :
    p++[b] ∈ T.frontierPaths θ := by
  induction T generalizing p with
  | leaf xs => simp [vertexPaths] at hc
  | node left q right ihL ihR =>
    cases p with
    | nil =>
      change θ<q at hpθ
      rw [frontierPaths,if_pos hpθ]
      cases b
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨[],left.frontier_root_mem θ hvθ,rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨[],right.frontier_root_mem θ hvθ,rfl⟩)
    | cons d p =>
      cases d
      · have hc' := (left_path_mem left right q (p++[b])).mp hc
        have hp' := left.vertexPaths_prefix p [b] hc'
        have hqθ : θ<q := hpθ.trans (hT.2.2.2.1 _ (left.vertexValue_mem p hp'))
        have hfront := ihL hT.1 p hc' hpθ hvθ
        rw [frontierPaths,if_pos hqθ]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p++[b],hfront,rfl⟩)
      · have hc' := (right_path_mem left right q (p++[b])).mp hc
        have hp' := right.vertexPaths_prefix p [b] hc'
        have hqθ : θ<q := hpθ.trans_le (hT.2.2.2.2 _ (right.vertexValue_mem p hp'))
        have hfront := ihR hT.2.1 p hc' hpθ hvθ
        rw [frontierPaths,if_pos hqθ]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p++[b],hfront,rfl⟩)

/-- The actual upper-cut frontier root budget from the actual rank envelope. -/
theorem cartesian_frontier_budget (xs : List ℝ) (B y W : ℝ) (hB : 0 ≤ B)
    (hK : 1 ≤ strictRankCount xs.length (fun i => xs[i.val]) (B+Real.exp y))
    (hcount : (strictRankCount xs.length (fun i => xs[i.val]) (B+Real.exp y) : ℝ)*
      (B+Real.exp y)^Silver.nu ≤ W) :
    (∑ p ∈ (cartesianTree xs).frontierPaths (B+Real.exp y),(cartesianTree xs).effectiveWeight B p) ≤ 2*W := by
  have hθ : 0 ≤ B+Real.exp y := add_nonneg hB (Real.exp_nonneg _)
  have hfront := (cartesianTree xs).frontier_weight_bound (cartesianTree_valid xs) B (B+Real.exp y) hθ
  rw [cartesianTree_threshold_gap_count xs (B+Real.exp y) hθ] at hfront
  have hp : (Real.exp y)^Silver.nu=Real.exp (Silver.nu*y) := by
    rw [← Real.exp_mul,mul_comm y Silver.nu]
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_left,max_eq_left (Real.exp_nonneg y),hp] at hfront
  have hweight := effective_count_weight_bound xs.length _ B W y hB hK hcount
  have hsum :
      (((strictRankCount xs.length (fun i => xs[i.val]) (B+Real.exp y) : ℕ) : ℝ)+1)*Real.exp (Silver.nu*y) ≤ 2*W := by
    simpa only [mul_comm] using hweight
  exact hfront.trans hsum

end
end SilverAudit.Bands
