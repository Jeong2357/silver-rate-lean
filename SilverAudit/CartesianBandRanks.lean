-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CartesianRankInsertion

namespace SilverAudit.Bands
open Set
noncomputable section
set_option maxHeartbeats 3400000

def ScheduleTree.vertexLogBand (T : ScheduleTree) (L H : ℝ) : Finset (List Bool) :=
  T.vertexPaths.filter (fun p => Real.log (T.vertexValue p) ∈ Icc L H)

/-- Exact finite correspondence of all vertices in a raw logarithmic band
with the actual sorted ranks in that same band, including equal step values. -/
theorem ScheduleTree.sum_vertexLogBand_rank (T : ScheduleTree) (hT : T.Cartesian) (L H : ℝ) (f : ℕ → ℝ) :
    (∑ p ∈ T.vertexLogBand L H,f (T.vertexRank p))=
      ∑ i ∈ logRankWindow T.schedule.length (fun j => T.schedule[j.val]) L H,f i.val := by
  classical
  apply Finset.sum_bij (fun p hp => (⟨T.vertexRank p,T.vertexRank_lt p (Finset.mem_filter.mp hp).1⟩ : Fin T.schedule.length))
  · intro p hp
    obtain ⟨hpv,hplog⟩ := Finset.mem_filter.mp hp
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [T.vertexRank_value hT p hpv]
    exact ⟨(T.vertexValue_positive_iff hT p).mpr hpv,hplog⟩
  · intro p hp q hq heq
    exact T.vertexRank_injective (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 (congrArg Fin.val heq)
  · intro i hi
    obtain ⟨hpos,hlog⟩ := (Finset.mem_filter.mp hi).2
    let j : Fin T.schedule.length := rankOrder T.schedule.length (fun k => T.schedule[k.val]) i
    have hjpos : 0 < T.schedule[j.val] := by
      change 0 < max (T.schedule[j.val]) 0 at hpos
      exact (lt_max_iff.mp hpos).resolve_right (lt_irrefl 0)
    obtain ⟨p,hp,hpi⟩ := T.vertexIndex_surjective hT j.val j.isLt hjpos
    have hσ : rankOrder T.schedule.length (fun k => T.schedule[k.val]) ⟨T.vertexRank p,T.vertexRank_lt p hp⟩=
        rankOrder T.schedule.length (fun k => T.schedule[k.val]) i := by
      rw [T.vertexRank_original p hp]
      exact Fin.ext hpi
    have hrank := (rankOrder T.schedule.length (fun k => T.schedule[k.val])).injective hσ
    have hval : T.vertexValue p=rankedValue T.schedule.length (fun k => T.schedule[k.val]) i := by
      rw [← T.vertexRank_value hT p hp,hrank]
    refine ⟨p,Finset.mem_filter.mpr ⟨hp,?_⟩,hrank⟩
    rw [hval]
    exact hlog
  · intro p hp
    rfl

end
end SilverAudit.Bands
