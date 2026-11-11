-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CartesianParentOrder

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 2800000

def ScheduleTree.vertexRank (T : ScheduleTree) (p : List Bool) : ℕ :=
  if hp : p ∈ T.vertexPaths then
    ((rankOrder T.schedule.length (fun i => T.schedule[i.val])).symm ⟨T.vertexIndex p,T.vertexIndex_lt p hp⟩).val
  else 0

theorem ScheduleTree.vertexRank_lt (T : ScheduleTree) (p : List Bool) (hp : p ∈ T.vertexPaths) :
    T.vertexRank p<T.schedule.length := by
  unfold vertexRank
  rw [dif_pos hp]
  exact Fin.isLt _

theorem ScheduleTree.vertexRank_original (T : ScheduleTree) (p : List Bool) (hp : p ∈ T.vertexPaths) :
    rankOrder T.schedule.length (fun i => T.schedule[i.val]) ⟨T.vertexRank p,T.vertexRank_lt p hp⟩=
      ⟨T.vertexIndex p,T.vertexIndex_lt p hp⟩ := by
  simp only [vertexRank,dif_pos hp,Fin.eta,Equiv.apply_symm_apply]

theorem ScheduleTree.vertexRank_value (T : ScheduleTree) (hT : T.Cartesian) (p : List Bool) (hp : p ∈ T.vertexPaths) :
    rankedValue T.schedule.length (fun i => T.schedule[i.val]) ⟨T.vertexRank p,T.vertexRank_lt p hp⟩=
      T.vertexValue p := by
  unfold rankedValue
  rw [T.vertexRank_original p hp]
  change max (T.schedule[T.vertexIndex p]'(T.vertexIndex_lt p hp)) 0=T.vertexValue p
  rw [T.vertexIndex_value p hp,max_eq_left]
  exact ((T.vertexValue_positive_iff hT p).mpr hp).le

/-- Exact compatibility of tree vertices with the original ranking convention. -/
theorem ScheduleTree.vertexRank_order (T : ScheduleTree) (hT : T.Cartesian) (p q : List Bool)
    (hp : p ∈ T.vertexPaths) (hq : q ∈ T.vertexPaths)
    (horder : T.vertexValue q<T.vertexValue p ∨
      T.vertexValue q=T.vertexValue p ∧ T.vertexIndex p<T.vertexIndex q) :
    T.vertexRank p<T.vertexRank q := by
  by_contra hn
  have hqp : T.vertexRank q ≤ T.vertexRank p := le_of_not_gt hn
  let rp : Fin T.schedule.length := ⟨T.vertexRank p,T.vertexRank_lt p hp⟩
  let rq : Fin T.schedule.length := ⟨T.vertexRank q,T.vertexRank_lt q hq⟩
  have hsorted := rankedValue_antitone T.schedule.length (fun i => T.schedule[i.val]) (show rq ≤ rp from hqp)
  rw [T.vertexRank_value hT p hp,T.vertexRank_value hT q hq] at hsorted
  rcases horder with hh | ⟨hh,hi⟩
  · linarith
  · have hval : rankedValue T.schedule.length (fun i => T.schedule[i.val]) rq=
        rankedValue T.schedule.length (fun i => T.schedule[i.val]) rp := by
      rw [T.vertexRank_value hT p hp,T.vertexRank_value hT q hq,hh]
    have htie := rankOrder_ties T.schedule.length (fun i => T.schedule[i.val]) rq rp (show rq ≤ rp from hqp) hval
    rw [T.vertexRank_original q hq,T.vertexRank_original p hp] at htie
    change T.vertexIndex q ≤ T.vertexIndex p at htie
    omega

theorem ScheduleTree.parent_rank_lt (T : ScheduleTree) (hT : T.Cartesian) (p : List Bool) (b : Bool)
    (hc : p++[b] ∈ T.vertexPaths) : T.vertexRank p<T.vertexRank (p++[b]) := by
  have hp := (T.parent_priority hT p b hc).1
  exact T.vertexRank_order hT p (p++[b]) hp hc (T.parent_lex_priority hT p b hc)

end
end SilverAudit.Bands
