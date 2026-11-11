-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TilePhaseClocks

namespace SilverAudit.Tiles
open Bands SignedIntervals
noncomputable section
set_option maxHeartbeats 4400000

theorem sum_level_first_bit {α : Type*} [AddCommMonoid α] (d : ℕ) (f : List Bool → α) :
    (∑ v ∈ levelWords (d+1),f v)=
      (∑ a ∈ levelWords d,f (false::a))+(∑ a ∈ levelWords d,f (true::a)) := by
  classical
  rw [Nat.add_comm d 1,sum_levelWords_add,← levelWords_one]
  rw [Finset.sum_image (fun a ha b hb heq => by simpa using heq),Fintype.sum_bool]
  simp only [List.singleton_append]
  exact add_comm _ _

theorem negativeMass_singleton_of_nonneg (h : ℝ) (hh : 0 ≤ h) : negativeMass [h]=0 := by
  simp [negativeMass,max_eq_right (neg_nonpos.mpr hh)]

theorem negativeMass_split (T : ScheduleTree) (v : List Bool) (hv : 0<T.vertexValue v) :
    negativeMass (T.descend v).schedule=
      negativeMass (T.descend (v++[false])).schedule+negativeMass (T.descend (v++[true])).schedule := by
  rw [T.schedule_split v hv,SignedPhase.negativeMass_append,SignedPhase.negativeMass_append,
    negativeMass_singleton_of_nonneg _ hv.le,add_zero]

/-- Cutting at positive selected pivots partitions all negative steps exactly. -/
theorem complete_leaf_negative_mass (T : ScheduleTree) (v : List Bool) (depth : ℕ)
    (hgood : ∀ a : List Bool,a.length < depth → 0<T.vertexValue (v++a)) :
    (∑ a ∈ levelWords depth,negativeMass (T.descend (v++a)).schedule)=
      negativeMass (T.descend v).schedule := by
  classical
  induction depth generalizing v with
  | zero => rw [levelWords_zero,Finset.sum_singleton,List.append_nil]
  | succ d ih =>
    rw [sum_level_first_bit]
    have hleft : ∀ a : List Bool,a.length < d → 0<T.vertexValue ((v++[false])++a) := by
      intro a ha
      simpa only [List.append_assoc,List.singleton_append] using hgood (false::a) (by simpa using Nat.succ_lt_succ ha)
    have hright : ∀ a : List Bool,a.length < d → 0<T.vertexValue ((v++[true])++a) := by
      intro a ha
      simpa only [List.append_assoc,List.singleton_append] using hgood (true::a) (by simpa using Nat.succ_lt_succ ha)
    have hroot : 0<T.vertexValue v := by simpa using hgood [] (by simp)
    simpa only [List.append_assoc,List.singleton_append] using
      (congrArg₂ (·+·) (ih (v++[false]) hleft) (ih (v++[true]) hright)).trans
        (negativeMass_split T v hroot).symm

theorem totalNegative_tileGaps (T : ScheduleTree) (v : List Bool) (B Λ η : ℝ)
    (hB : 2 ≤ B) (hgood : ∀ a : List Bool,a.length ≤ 2 → T.IsGood (v++a) B Λ η) :
    HighInterpolation.totalNegative (tileGaps T v)=negativeMass (T.descend v).schedule := by
  classical
  have hp : ∀ a : List Bool,a.length < 3 → 0<T.vertexValue (v++a) := by
    intro a ha
    have hg := (hgood a (by omega)).1
    linarith
  have hs := complete_leaf_negative_mass T v 3 hp
  rw [← levelWords_three,Finset.sum_image (fun a ha b hb heq => tileBits_injective heq)] at hs
  exact hs

end
end SilverAudit.Tiles
