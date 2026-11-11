-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.PositiveRefinementLemma

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 3000000

theorem ScheduleTree.schedule_le_root (left right : ScheduleTree) (q : ℝ)
    (hT : (ScheduleTree.node left q right).Cartesian) :
    ∀ x ∈ (ScheduleTree.node left q right).schedule,x ≤ q := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact (hT.2.2.2.1 x hx).le
  · rcases List.mem_cons.mp hx with hx | hx
    · exact le_of_eq hx
    · exact hT.2.2.2.2 x hx

/-- The earliest maximal-positive-pivot rule determines one actual tree,
including every signed nonpositive leaf interval. -/
theorem ScheduleTree.cartesian_unique (T U : ScheduleTree) (hT : T.Cartesian) (hU : U.Cartesian)
    (hraw : T.schedule=U.schedule) : T=U := by
  classical
  induction T generalizing U with
  | leaf xs =>
    cases U with
    | leaf ys => exact congrArg ScheduleTree.leaf hraw
    | node left q right =>
      have hmem : q ∈ (ScheduleTree.node left q right).schedule := List.mem_append_right _ List.mem_cons_self
      rw [← hraw] at hmem
      have hh := hT q hmem
      exact False.elim (not_lt_of_ge hh hU.2.2.1)
  | node left q right ihL ihR =>
    cases U with
    | leaf ys =>
      have hmem : q ∈ (ScheduleTree.node left q right).schedule := List.mem_append_right _ List.mem_cons_self
      rw [hraw] at hmem
      have hh := hU q hmem
      exact False.elim (not_lt_of_ge hh hT.2.2.1)
    | node left' q' right' =>
      have hmem : q ∈ (ScheduleTree.node left q right).schedule := List.mem_append_right _ List.mem_cons_self
      have hmem' : q' ∈ (ScheduleTree.node left' q' right').schedule := List.mem_append_right _ List.mem_cons_self
      have hle : q ≤ q' := (schedule_le_root left' right' q' hU) q (hraw ▸ hmem)
      have hle' : q' ≤ q := (schedule_le_root left right q hT) q' (hraw.symm ▸ hmem')
      have hq : q'=q := le_antisymm hle' hle
      subst q'
      have hnot : q ∉ left.schedule := fun hm => lt_irrefl q (hT.2.2.2.1 q hm)
      have hnot' : q ∉ left'.schedule := fun hm => lt_irrefl q (hU.2.2.2.1 q hm)
      have hidx := congrArg (List.idxOf q) hraw
      simp only [schedule,List.idxOf_append_of_notMem hnot,List.idxOf_append_of_notMem hnot',List.idxOf_cons_self,Nat.add_zero] at hidx
      have hleft : left.schedule=left'.schedule := List.append_inj_left hraw hidx
      have htail : q::right.schedule=q::right'.schedule := List.append_inj_right hraw hidx
      have hright : right.schedule=right'.schedule := (List.cons.inj htail).2
      have hL := ihL left' hT.1 hU.1 hleft
      have hR := ihR right' hT.2.1 hU.2.1 hright
      rw [hL,hR]

end
end SilverAudit.Bands
