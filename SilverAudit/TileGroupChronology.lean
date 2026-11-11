-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TileChainAssembly

namespace SilverAudit.Tiles
open Bands SignedIntervals
noncomputable section
set_option maxHeartbeats 5400000

def exteriorStep (T : ScheduleTree) (v : List Bool) (h : ℝ) : Option (List Bool) → ℝ
  | none => h
  | some a => T.vertexValue (v++a)

theorem followingTarget_single_left : followingTarget [false]=some [] := by
  simpa only [exteriorLine,List.nil_append,List.replicate_zero,List.append_nil] using followingTarget_exteriorLine [] 0
theorem followingTarget_single_right : followingTarget [true]=none := by decide +kernel

theorem exteriorStep_append (T : ScheduleTree) (v a b : List Bool) (h : ℝ) :
    exteriorStep T v h (followingTarget (a++b))=
      exteriorStep T (v++a) (exteriorStep T v h (followingTarget a)) (followingTarget b) := by
  rw [followingTarget_append]
  cases hf : followingTarget b <;> simp [hf,exteriorStep,List.append_assoc]

theorem exteriorStep_left (T : ScheduleTree) (v a : List Bool) (h : ℝ) :
    exteriorStep T (v++[false]) (T.vertexValue v) (followingTarget a)=
      exteriorStep T v h (followingTarget (false::a)) := by
  have hh := exteriorStep_append T v [false] a h
  simpa only [followingTarget_single_left,exteriorStep,List.append_nil,List.singleton_append] using hh.symm

theorem exteriorStep_right (T : ScheduleTree) (v a : List Bool) (h : ℝ) :
    exteriorStep T (v++[true]) h (followingTarget a)=exteriorStep T v h (followingTarget (true::a)) := by
  have hh := exteriorStep_append T v [true] a h
  simpa only [followingTarget_single_right,exteriorStep,List.singleton_append] using hh.symm

/-- The literal chronological depth-d high groups, with the actual
selected exterior pivot after each group. -/
def completeGroups (T : ScheduleTree) (v : List Bool) : ℕ → ℝ → List TileGroup
  | 0,h => [⟨v,h⟩]
  | d+1,h => completeGroups T (v++[false]) d (T.vertexValue v)++completeGroups T (v++[true]) d h

theorem completeGroups_length (T : ScheduleTree) (v : List Bool) (d : ℕ) (h : ℝ) :
    (completeGroups T v d h).length=2^d := by
  induction d generalizing v h with
  | zero => rfl
  | succ d ih => simp only [completeGroups,List.length_append,ih,pow_succ]; omega

theorem chainSchedule_append (T : ScheduleTree) (as bs : List TileGroup) :
    chainSchedule T (as++bs)=chainSchedule T as++chainSchedule T bs := by
  induction as with
  | nil => simp [chainSchedule]
  | cons a as ih => simp only [List.cons_append,chainSchedule,ih,List.append_assoc]

/-- Every original signed step and the final exterior step belongs to
exactly one chronological group in the actual constructed list. -/
theorem completeGroups_schedule (T : ScheduleTree) (v : List Bool) (d : ℕ) (h : ℝ)
    (hpos : ∀ a : List Bool,a.length < d → 0<T.vertexValue (v++a)) :
    chainSchedule T (completeGroups T v d h)=(T.descend v).schedule++[h] := by
  induction d generalizing v h with
  | zero => simp [completeGroups,chainSchedule,groupSchedule]
  | succ d ih =>
    have hL : ∀ a : List Bool,a.length < d → 0<T.vertexValue ((v++[false])++a) := by
      intro a ha
      simpa only [List.append_assoc,List.singleton_append] using hpos (false::a) (by simpa using Nat.succ_lt_succ ha)
    have hR : ∀ a : List Bool,a.length < d → 0<T.vertexValue ((v++[true])++a) := by
      intro a ha
      simpa only [List.append_assoc,List.singleton_append] using hpos (true::a) (by simpa using Nat.succ_lt_succ ha)
    have hv : 0<T.vertexValue v := by simpa using hpos [] (by simp)
    rw [completeGroups,chainSchedule_append,ih _ _ hL,ih _ _ hR,T.schedule_split v hv]
    simp only [List.append_assoc]

/-- The recursive chronological list has the exact finite depth-d address
enumeration, including its prescribed following pivot at each address. -/
theorem completeGroups_sum (T : ScheduleTree) (v : List Bool) (d : ℕ) (h : ℝ) (f : TileGroup → ℝ) :
    ((completeGroups T v d h).map f).sum=
      ∑ a ∈ levelWords d,f ⟨v++a,exteriorStep T v h (followingTarget a)⟩ := by
  classical
  induction d generalizing v h with
  | zero => simp [completeGroups,levelWords_zero,followingTarget,exteriorStep]
  | succ d ih =>
    rw [completeGroups,List.map_append,List.sum_append,ih,ih,sum_level_first_bit]
    congr 1
    · apply Finset.sum_congr rfl
      intro a ha
      apply congrArg f
      congr 1
      · simp only [List.append_assoc,List.singleton_append]
      · exact exteriorStep_left T v a h
    · apply Finset.sum_congr rfl
      intro a ha
      apply congrArg f
      congr 1
      · simp only [List.append_assoc,List.singleton_append]
      · exact exteriorStep_right T v a h

theorem chainCost_eq_sum (T : ScheduleTree) (Λ cstar : ℝ) (gs : List TileGroup) :
    chainCost T Λ cstar gs=(gs.map (groupCost T Λ cstar)).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [chainCost,List.map_cons,List.sum_cons,ih]

theorem completeGroups_score (T : ScheduleTree) (v : List Bool) (d : ℕ) (h Λ cstar : ℝ) :
    ((completeGroups T v d h).map (fun g => tileScore T g.root Λ cstar)).sum=
      (∑ j ∈ Finset.range 3,highDepthWeight j/HighAffine.D.real*
        (∑ b ∈ levelWords (d+j),T.effectiveGain (v++b) Λ))+
      cstar*(∑ j ∈ Finset.range 3,∑ b ∈ levelWords (d+j),|T.effectiveGain (v++b) Λ|) := by
  rw [completeGroups_sum]
  exact complete_tileScore_sum T v d Λ cstar

end
end SilverAudit.Tiles
