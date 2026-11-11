-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TreeCutLog

namespace SilverAudit.Bands
open Capacity
noncomputable section
set_option maxHeartbeats 3000000

theorem ScheduleTree.rankPrefix_markedAbove (T : ScheduleTree) (hT : T.Cartesian) (K : ℕ) (B : ℝ)
    (hbig : ∀ i : Fin T.schedule.length,i.val<K →
      B < rankedValue T.schedule.length (fun j => T.schedule[j.val]) i) :
    MarkedAbove T (fun p => decide (T.vertexRank p<K)) [] B := by
  intro p hp hs
  have hsel : T.vertexRank p<K := by simpa using hs
  have hh := hbig ⟨T.vertexRank p,T.vertexRank_lt p hp⟩ hsel
  rw [T.vertexRank_value hT p hp] at hh
  exact hh

/-- Exact equality of the actual recursive Cartesian logarithm and the
previously audited ranked chronological cut state. -/
theorem ScheduleTree.cutLogState_rank (T : ScheduleTree) (hT : T.Cartesian) (K : ℕ) (B Λ : ℝ)
    (hB : 0 < B) (hΛ : 0 ≤ Λ)
    (hbig : ∀ i : Fin T.schedule.length,i.val<K →
      B < rankedValue T.schedule.length (fun j => T.schedule[j.val]) i) :
    T.cutLogState (fun p => decide (T.vertexRank p<K)) [] B Λ=
      rankPaddedLog T.schedule.length (fun i => T.schedule[i.val]) K B Λ := by
  have hpos : ∀ i : Fin T.schedule.length,i.val<K →
      0 < rankedValue T.schedule.length (fun j => T.schedule[j.val]) i := fun i hi => hB.trans (hbig i hi)
  rw [T.cutLogState_eq _ [] B Λ hB hΛ (T.rankPrefix_mark_closed hT K) (T.rankPrefix_markedAbove hT K B hbig),
    T.pruningGaps_rank_prefix hT K hpos,T.marked_rank_prefix hT K hpos]
  unfold signedMarking
  rw [markedPivots_ofFn]
  rfl

theorem ScheduleTree.cutPotentialState_rank (T : ScheduleTree) (hT : T.Cartesian) (K : ℕ) (B Λ : ℝ)
    (hbig : ∀ i : Fin T.schedule.length,i.val<K →
      0 < rankedValue T.schedule.length (fun j => T.schedule[j.val]) i) :
    T.cutPotentialState (fun p => decide (T.vertexRank p<K)) [] B Λ=
      rankPaddedPotential T.schedule.length (fun i => T.schedule[i.val]) K B Λ := by
  rw [T.cutPotentialState_eq,T.pruningGaps_rank_prefix hT K hbig]
  rfl

end
end SilverAudit.Bands
