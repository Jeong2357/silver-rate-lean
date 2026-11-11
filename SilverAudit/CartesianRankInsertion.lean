-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.PriorityIncrement

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 3400000

theorem ScheduleTree.ranks_before_vertex (T : ScheduleTree) (hT : T.Cartesian) (p : List Bool)
    (hp : p ∈ T.vertexPaths) (B : ℝ) (hstep : B < T.vertexValue p) :
    ∀ i : Fin T.schedule.length,i.val<T.vertexRank p+1 →
      B < rankedValue T.schedule.length (fun j => T.schedule[j.val]) i := by
  intro i hi
  have hir : i.val ≤ T.vertexRank p := by omega
  have hm := rankedValue_antitone T.schedule.length (fun j => T.schedule[j.val])
    (show i ≤ ⟨T.vertexRank p,T.vertexRank_lt p hp⟩ from hir)
  rw [T.vertexRank_value hT p hp] at hm
  exact hstep.trans_le hm

/-- Actual ranked insertions and actual Cartesian split gains are identical,
including equal-valued steps inserted in chronological order. -/
theorem ScheduleTree.rank_gain_eq (T : ScheduleTree) (hT : T.Cartesian) (p : List Bool)
    (hp : p ∈ T.vertexPaths) (B Λ : ℝ) (hB : 0 < B) (hΛ : 0 ≤ Λ) (hstep : B < T.vertexValue p) :
    rankPaddedGain T.schedule.length (fun j => T.schedule[j.val]) (T.vertexRank p) B Λ=T.splitGain p B Λ := by
  let K := T.vertexRank p
  let keep0 : List Bool → Bool := fun q => decide (T.vertexRank q<K)
  let keep1 : List Bool → Bool := fun q => decide (T.vertexRank q<K+1)
  have hbig1 := T.ranks_before_vertex hT p hp B hstep
  have hbig0 : ∀ i : Fin T.schedule.length,i.val<K →
      B < rankedValue T.schedule.length (fun j => T.schedule[j.val]) i := by
    intro i hi
    exact hbig1 i (by omega)
  have h0 := T.cutLogState_telescoping keep0 [] B Λ hB hΛ
    (T.rankPrefix_mark_closed hT K) (T.rankPrefix_markedAbove hT K B hbig0)
  have h1 := T.cutLogState_telescoping keep1 [] B Λ hB hΛ
    (T.rankPrefix_mark_closed hT (K+1)) (T.rankPrefix_markedAbove hT (K+1) B hbig1)
  rw [T.cutLogState_rank hT K B Λ hB hΛ hbig0] at h0
  rw [T.cutLogState_rank hT (K+1) B Λ hB hΛ hbig1] at h1
  have hdiff := sum_priority_increment T.vertexPaths T.vertexRank (fun q => T.splitGain q B Λ) p hp T.vertexRank_injective
  simp only [keep0,keep1,List.nil_append,decide_eq_true_eq] at h0 h1
  unfold rankPaddedGain
  dsimp only [K] at h0 h1
  linarith

theorem ScheduleTree.rank_drop_eq (T : ScheduleTree) (hT : T.Cartesian) (p : List Bool)
    (hp : p ∈ T.vertexPaths) (B Λ : ℝ) (hB : 0 < B) (hstep : B < T.vertexValue p) :
    rankPaddedPotential T.schedule.length (fun j => T.schedule[j.val]) (T.vertexRank p) B Λ-
      rankPaddedPotential T.schedule.length (fun j => T.schedule[j.val]) (T.vertexRank p+1) B Λ=T.splitDrop p B Λ := by
  let K := T.vertexRank p
  let keep0 : List Bool → Bool := fun q => decide (T.vertexRank q<K)
  let keep1 : List Bool → Bool := fun q => decide (T.vertexRank q<K+1)
  have hbig1 : ∀ i : Fin T.schedule.length,i.val<K+1 →
      0 < rankedValue T.schedule.length (fun j => T.schedule[j.val]) i :=
    fun i hi => hB.trans (T.ranks_before_vertex hT p hp B hstep i hi)
  have hbig0 : ∀ i : Fin T.schedule.length,i.val<K →
      0 < rankedValue T.schedule.length (fun j => T.schedule[j.val]) i := fun i hi => hbig1 i (by omega)
  have h0 := T.cutPotentialState_telescoping keep0 [] B Λ (T.rankPrefix_mark_closed hT K)
  have h1 := T.cutPotentialState_telescoping keep1 [] B Λ (T.rankPrefix_mark_closed hT (K+1))
  rw [T.cutPotentialState_rank hT K B Λ hbig0] at h0
  rw [T.cutPotentialState_rank hT (K+1) B Λ hbig1] at h1
  have hdiff := sum_priority_increment T.vertexPaths T.vertexRank (fun q => T.splitDrop q B Λ) p hp T.vertexRank_injective
  simp only [keep0,keep1,List.nil_append,decide_eq_true_eq] at h0 h1
  dsimp only [K] at h0 h1
  linarith

/-- The excess budget already proved for actual ranked cuts applies to the
same actual local Cartesian excess, with no comparison error. -/
theorem ScheduleTree.rank_excess_eq (T : ScheduleTree) (hT : T.Cartesian) (p : List Bool)
    (hp : p ∈ T.vertexPaths) (B Λ : ℝ) (hB : 0 < B) (hΛ : 0 ≤ Λ) (hstep : B < T.vertexValue p) :
    rankPaddedExcess T.schedule.length (fun j => T.schedule[j.val]) (T.vertexRank p) B Λ=T.splitExcess p B Λ := by
  unfold rankPaddedExcess
  rw [T.ranked_weight hT p hp B hstep,T.rank_gain_eq hT p hp B Λ hB hΛ hstep,
    T.rank_drop_eq hT p hp B Λ hB hstep]
  unfold effectiveWeight splitExcess splitDrop splitGain Silver.excess
  rw [max_eq_left (sub_nonneg.mpr hstep.le)]
  ring

end
end SilverAudit.Bands
