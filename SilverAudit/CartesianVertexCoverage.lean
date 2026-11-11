-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CartesianIndices

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 2800000

/-- Every positive original step occurs at a unique actual Cartesian vertex. -/
theorem ScheduleTree.vertexIndex_surjective (T : ScheduleTree) (hT : T.Cartesian)
    (i : ℕ) (hi : i<T.schedule.length) (hpositive : 0 < T.schedule[i]) :
    ∃ p ∈ T.vertexPaths,T.vertexIndex p=i := by
  induction T generalizing i with
  | leaf xs => exact False.elim (not_lt_of_ge (hT _ (List.getElem_mem hi)) hpositive)
  | node left q right ihL ihR =>
    by_cases hil : i<left.schedule.length
    · have hpositiveL : 0 < left.schedule[i] := by
        simpa only [schedule,List.getElem_append_left hil] using hpositive
      obtain ⟨p,hp,hpi⟩ := ihL hT.1 i hil hpositiveL
      exact ⟨false::p,(left_path_mem left right q p).mpr hp,hpi⟩
    · by_cases hieq : i=left.schedule.length
      · exact ⟨[],root_mem left right q,by simpa only [vertexIndex] using hieq.symm⟩
      · let j := i-left.schedule.length-1
        have hin : i<left.schedule.length+(right.schedule.length+1) := by
          simpa only [schedule,List.length_append,List.length_cons] using hi
        have hj : j<right.schedule.length := by dsimp [j]; omega
        have hieq' : i-left.schedule.length=j+1 := by dsimp [j]; omega
        have hpositiveR : 0 < right.schedule[j] := by
          simpa only [schedule,List.getElem_append_right (le_of_not_gt hil),hieq',List.getElem_cons_succ] using hpositive
        obtain ⟨p,hp,hpi⟩ := ihR hT.2.1 j hj hpositiveR
        refine ⟨true::p,(right_path_mem left right q p).mpr hp,?_⟩
        change left.schedule.length+1+right.vertexIndex p=i
        rw [hpi]
        dsimp [j]
        omega

end
end SilverAudit.Bands
