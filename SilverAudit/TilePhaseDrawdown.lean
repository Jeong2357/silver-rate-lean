-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ActualTileParameters

namespace SilverAudit.Bands
open SignedIntervals
noncomputable section
set_option maxHeartbeats 4000000

theorem right_succ_path (p : List Bool) (j : ℕ) :
    (p++[true])++List.replicate j true=p++List.replicate (j+1) true := by
  simp only [List.replicate_succ,List.append_assoc,List.singleton_append]

/-- Every selected good pivot resets its interval drawdown onto its
right child; iteration gives the literal final gap debt. -/
theorem ScheduleTree.good_right_drawdown (T : ScheduleTree) (p : List Bool) (j : ℕ) (B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1)
    (hgood : ∀ i : ℕ,i<j → T.IsGood (p++List.replicate i true) B Λ η) :
    drawdown (T.descend p).schedule=drawdown (T.descend (p++List.replicate j true)).schedule := by
  induction j generalizing p with
  | zero => simp only [List.replicate_zero,List.append_nil]
  | succ j ih =>
    have hp : T.IsGood p B Λ η := by simpa only [List.replicate_zero,List.append_nil] using hgood 0 (by omega)
    have hreset := (T.record_virtual_split p B Λ η hB hΛ hη hp).2.2
    have htail : ∀ i : ℕ,i<j → T.IsGood ((p++[true])++List.replicate i true) B Λ η := by
      intro i hi
      rw [right_succ_path]
      exact hgood (i+1) (by omega)
    calc
      _ = drawdown (T.descend (p++[true])).schedule := hreset
      _ = drawdown (T.descend ((p++[true])++List.replicate j true)).schedule := ih _ htail
      _ = _ := by rw [right_succ_path]

theorem ScheduleTree.exterior_gap_sum (T : ScheduleTree) (p : List Bool) (j : ℕ) (B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1)
    (hgood : ∀ i : ℕ,i<j → T.IsGood ((p++[false])++List.replicate i true) B Λ η) :
    (T.descend ((p++[false])++List.replicate j true)).schedule.sum+T.vertexValue p=
      T.intervalMass ((p++[false])++List.replicate j true)+T.virtualPivot p := by
  have hd := T.good_right_drawdown (p++[false]) j B Λ η hB hΛ hη hgood
  unfold ScheduleTree.intervalMass ScheduleTree.virtualPivot ScheduleTree.leftDebt
  rw [hd]
  unfold drawdown
  ring

end
end SilverAudit.Bands

namespace SilverAudit.Tiles
open Bands SignedIntervals
noncomputable section
set_option maxHeartbeats 4600000

theorem selected_gap_sum (T : ScheduleTree) (v a p : List Bool) (d : ℕ) (B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1) (ha : a.length=d+1) (htarget : followingTarget a=some p)
    (hgood : ∀ b : List Bool,b.length ≤ d → T.IsGood (v++b) B Λ η) :
    (T.descend (v++a)).schedule.sum+T.vertexValue (v++p)=T.intervalMass (v++a)+T.virtualPivot (v++p) := by
  have han : a.all id ≠ true := by
    intro ht
    have hn := (followingTarget_none a).mpr ht
    rw [htarget] at hn
    cases hn
  obtain ⟨j,hj⟩ := exteriorAddress_spec a han
  have hf : followingTarget a=some (exteriorAddress a han) := by rw [followingTarget,dif_neg han]
  have hp := Option.some.inj (hf.symm.trans htarget)
  rw [hp] at hj
  have hlen := congrArg List.length hj
  simp only [List.length_append,List.length_cons,List.length_replicate] at hlen
  have hgoodline : ∀ i : ℕ,i<j → T.IsGood (((v++p)++[false])++List.replicate i true) B Λ η := by
    intro i hi
    have heq : ((v++p)++[false])++List.replicate i true=v++(p++false::List.replicate i true) := by
      simp only [List.append_assoc,List.singleton_append]
    rw [heq]
    apply hgood
    simp only [List.length_append,List.length_cons,List.length_replicate]
    omega
  have hs := T.exterior_gap_sum (v++p) j B Λ η hB hΛ hη hgoodline
  have heq : ((v++p)++[false])++List.replicate j true=v++a := by
    rw [hj]
    simp only [List.append_assoc,List.singleton_append]
  rwa [heq] at hs

theorem terminal_gap_sum (T : ScheduleTree) (v : List Bool) (d : ℕ) (B Λ η h : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1)
    (hgood : ∀ a : List Bool,a.length ≤ d → T.IsGood (v++a) B Λ η) :
    (T.descend (v++List.replicate (d+1) true)).schedule.sum+h=
      T.intervalMass (v++List.replicate (d+1) true)+(h-1-drawdown (T.descend v).schedule) := by
  have hright : ∀ i : ℕ,i<d+1 → T.IsGood (v++List.replicate i true) B Λ η := by
    intro i hi
    exact hgood _ (by simp only [List.length_replicate]; omega)
  have hd := T.good_right_drawdown v (d+1) B Λ η hB hΛ hη hright
  unfold ScheduleTree.intervalMass
  rw [hd]
  unfold drawdown
  ring

end
end SilverAudit.Tiles
