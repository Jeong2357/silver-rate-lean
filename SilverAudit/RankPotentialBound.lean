-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.PaddedMassPower

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 1800000

theorem rank_gap_total_mass (n K : ℕ) (h : Fin n → ℝ) (hK : K ≤ n)
    (hbig : ∀ i : Fin n, i.val<K → 2 < rankedValue n h i) :
    ((cutGapLists n h (rankMask n h K) []).map positiveMass).sum=
      ∑ j ∈ Finset.Ico K n,rankAt n (rankedValue n h) j := by
  let S := markedSchedule n h (rankMask n h K) (rankMask_eligible n K h hbig) []
  have hgap : List.ofFn S.gaps++[S.tail]=cutGapLists n h (rankMask n h K) [] :=
    markedSchedule_gaps n h _ _ []
  rw [← hgap,List.map_append,List.map_ofFn,List.sum_append,List.sum_ofFn,List.map_singleton,List.sum_singleton]
  dsimp only [Function.comp_def]
  exact (rank_cut_mass n K h hK hbig).2

/-- The paper's rank-cut power upper bound, with all signed gap masses,
terminal padding, and the actual unselected ranked tail. -/
theorem rankPaddedPotential_upper (n K : ℕ) (h : Fin n → ℝ) (B Λ : ℝ) (hK : K ≤ n)
    (hbig : ∀ i : Fin n, i.val<K → 2 < rankedValue n h i) (hB : 0 ≤ B) (hΛ : 0 ≤ Λ) :
    rankPaddedPotential n h K B Λ ≤
      ((K : ℝ)+1)^(1-Silver.nu)*(∑ j ∈ Finset.Ico K n,rankAt n (rankedValue n h) j)^Silver.nu+
      ((K : ℝ)+1)*B^Silver.nu+Λ^Silver.nu := by
  have hb := padded_massPotential_total_bound (cutGapLists n h (rankMask n h K) []) B Λ hB hΛ
  rw [cutGapLists_length,rankMask_selected_length n K h hK,rank_gap_total_mass n K h hK hbig] at hb
  push_cast at hb
  exact hb

end
end SilverAudit.Bands
