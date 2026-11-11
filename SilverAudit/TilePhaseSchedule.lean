-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TileNegativeMass

namespace SilverAudit.Tiles
open Bands HighInterpolation
noncomputable section
set_option maxHeartbeats 4600000

/-- The eight physical blocks cover the original signed subtree and
its following exterior step in their original chronological order. -/
theorem tile_phase_schedule (T : ScheduleTree) (v : List Bool) (h B Λ η : ℝ)
    (hB : 2 ≤ B) (hgood : ∀ a : List Bool,a.length ≤ 2 → T.IsGood (v++a) B Λ η) :
    phaseSchedule (tileGaps T v) (tileSteps T v h)=(T.descend v).schedule++[h] := by
  have hpos (a : List Bool) (ha : a.length ≤ 2) : 0<T.vertexValue (v++a) := by
    have hg := (hgood a ha).1
    linarith
  have hroot := T.schedule_split v (by simpa using hpos [] (by simp))
  have hL := T.schedule_split (v++[false]) (hpos [false] (by simp))
  have hR := T.schedule_split (v++[true]) (hpos [true] (by simp))
  have hLL := T.schedule_split (v++[false,false]) (hpos [false,false] (by simp))
  have hLR := T.schedule_split (v++[false,true]) (hpos [false,true] (by simp))
  have hRL := T.schedule_split (v++[true,false]) (hpos [true,false] (by simp))
  have hRR := T.schedule_split (v++[true,true]) (hpos [true,true] (by simp))
  simp only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] at hL hR hLL hLR hRL hRR
  rw [hroot,hL,hR,hLL,hLR,hRL,hRR]
  simp [phaseSchedule,List.ofFn_succ,tileGaps,tileSteps,phasePivotWord,treeWords,
    HighVariation.parentNode,HighVariation.pivotOrder,tileBits,List.append_assoc]

end
end SilverAudit.Tiles
