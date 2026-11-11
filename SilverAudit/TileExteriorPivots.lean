-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TileGroupChronology

namespace SilverAudit.Tiles
open Bands SignedIntervals
noncomputable section
set_option maxHeartbeats 5400000

theorem selected_exterior_virtual (T : ScheduleTree) (v a p : List Bool) (d : ℕ) (B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1) (ha : a.length=d+1) (htarget : followingTarget a=some p)
    (hgood : ∀ b : List Bool,b.length ≤ d → T.IsGood (v++b) B Λ η) :
    T.vertexValue (v++p)-1-drawdown (T.descend (v++a)).schedule=T.virtualPivot (v++p) := by
  have hh := selected_gap_sum T v a p d B Λ η hB hΛ hη ha htarget hgood
  unfold ScheduleTree.intervalMass at hh
  unfold drawdown
  linarith only [hh]

/-- Every group's following exterior virtual pivot equals the actual
selected ancestor pivot, or the single original exterior virtual pivot. -/
theorem completeGroup_exterior (T : ScheduleTree) (v a : List Bool) (d : ℕ) (h B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1) (ha : a.length=d)
    (hgood : ∀ b : List Bool,b.length < d → T.IsGood (v++b) B Λ η) :
    groupKe T ⟨v++a,exteriorStep T v h (followingTarget a)⟩=
      relativePivot T v (h-1-drawdown (T.descend v).schedule) (followingTarget a) := by
  cases ht : followingTarget a with
  | none =>
    have har := (all_right_iff_replicate a).mp ((followingTarget_none a).mp ht)
    have hgline : ∀ i : ℕ,i<d → T.IsGood (v++List.replicate i true) B Λ η := by
      intro i hi
      exact hgood _ (by simpa only [List.length_replicate] using hi)
    have hd := T.good_right_drawdown v d B Λ η hB hΛ hη hgline
    change h-1-drawdown (T.descend (v++a)).schedule=h-1-drawdown (T.descend v).schedule
    rw [har,ha,← hd]
  | some p =>
    cases d with
    | zero =>
      have ha0 : a=[] := List.length_eq_zero_iff.mp ha
      subst a
      have hn : followingTarget []=none := by rfl
      rw [hn] at ht
      cases ht
    | succ d =>
      have hg : ∀ b : List Bool,b.length ≤ d → T.IsGood (v++b) B Λ η := fun b hb => hgood b (by omega)
      exact selected_exterior_virtual T v a p d B Λ η hB hΛ hη ha ht hg

theorem actualPairFactor_left_append (T : ScheduleTree) (v a : List Bool) (Λ Ke localKe : ℝ) :
    actualPairFactor T (v++a) Λ localKe [false]=actualPairFactor T v Λ Ke (a++[false]) := by
  have ht : followingTarget (a++[false])=some a := by
    rw [followingTarget_append,followingTarget_single_left]
    simp only [Option.elim_some,List.append_nil]
  unfold actualPairFactor
  rw [followingTarget_single_left,ht]
  simp only [relativePivot,List.append_nil,List.append_assoc]

theorem actualPairFactor_right_append (T : ScheduleTree) (v a : List Bool) (Λ Ke localKe : ℝ)
    (hlocal : localKe=relativePivot T v Ke (followingTarget a)) :
    actualPairFactor T (v++a) Λ localKe [true]=actualPairFactor T v Λ Ke (a++[true]) := by
  have ht : followingTarget (a++[true])=followingTarget a := by
    rw [followingTarget_append,followingTarget_single_right]
    rfl
  unfold actualPairFactor
  rw [followingTarget_single_right,ht]
  simp only [relativePivot,hlocal,List.append_assoc]

theorem completeGroup_pair_factors (T : ScheduleTree) (v a : List Bool) (d : ℕ) (h B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1) (ha : a.length=d)
    (hgood : ∀ b : List Bool,b.length < d → T.IsGood (v++b) B Λ η) :
    let g : TileGroup := ⟨v++a,exteriorStep T v h (followingTarget a)⟩
    let Ke := h-1-drawdown (T.descend v).schedule
    actualPairFactor T g.root Λ (groupKe T g) [false]*actualPairFactor T g.root Λ (groupKe T g) [true]=
      actualPairFactor T v Λ Ke (a++[false])*actualPairFactor T v Λ Ke (a++[true]) := by
  dsimp only
  rw [actualPairFactor_left_append,
    actualPairFactor_right_append T v a Λ _ _ (completeGroup_exterior T v a d h B Λ η hB hΛ hη ha hgood)]

end
end SilverAudit.Tiles
