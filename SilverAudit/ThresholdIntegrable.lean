-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.IntegratedLemma

namespace SilverAudit.Bands
open Set MeasureTheory Capacity
noncomputable section
set_option maxHeartbeats 2400000

/-- A global finite step-function representation of the actual threshold cut. -/
theorem effectiveRankLog_global (n : ℕ) (h : Fin n → ℝ) (B Λ y : ℝ) :
    effectiveRankLog n h B Λ y=rankPaddedLog n h 0 B Λ-
      ∑ i : Fin n,if B < rankedValue n h i ∧ y < Real.log (rankedValue n h i-B)
        then rankPaddedGain n h i.val B Λ else 0 := by
  have hh := sum_rank_between_differences n 0 (effectiveRankCount n h B y) (Nat.zero_le _)
    (strictRankCount_le n h (B+Real.exp y)) (fun K => rankPaddedLog n h K B Λ)
  simp only [Nat.zero_le,true_and,effectiveRankCount_lt_iff] at hh
  dsimp only [effectiveRankLog,rankPaddedGain]
  linarith

theorem effectiveRankLog_integrable (n : ℕ) (h : Fin n → ℝ) (B Λ L H : ℝ) :
    IntervalIntegrable (effectiveRankLog n h B Λ) volume L H := by
  classical
  have hs : ∀ i : Fin n,IntervalIntegrable
      (fun y => if B < rankedValue n h i ∧ y < Real.log (rankedValue n h i-B)
        then rankPaddedGain n h i.val B Λ else 0) volume L H := by
    intro i
    by_cases hi : B < rankedValue n h i
    · have hh : IntervalIntegrable ((Iio (Real.log (rankedValue n h i-B))).indicator
          (fun _ => rankPaddedGain n h i.val B Λ)) volume L H :=
        ⟨(intervalIntegrable_const.1).indicator measurableSet_Iio,
          (intervalIntegrable_const.2).indicator measurableSet_Iio⟩
      apply hh.congr
      intro y hy
      simp only [Set.indicator,mem_Iio,hi,true_and]
    · simp only [hi,false_and,if_false]
      exact intervalIntegrable_const
  have hsum : IntervalIntegrable (fun y => ∑ i : Fin n,
      if B < rankedValue n h i ∧ y < Real.log (rankedValue n h i-B)
        then rankPaddedGain n h i.val B Λ else 0) volume L H := by
    apply (IntervalIntegrable.sum Finset.univ (fun i hi => hs i)).congr
    intro y hy
    simp only [Finset.sum_apply]
  have hi := (intervalIntegrable_const (c := rankPaddedLog n h 0 B Λ)
    (μ := volume) (a := L) (b := H)).sub hsum
  apply hi.congr
  intro y hy
  exact (effectiveRankLog_global n h B Λ y).symm

theorem effectiveLogShift_integrable (n : ℕ) (h : Fin n → ℝ) (B Λ L H : ℝ) :
    IntervalIntegrable (fun y => effectiveRankLog n h B Λ y-Real.log Λ) volume L H :=
  (effectiveRankLog_integrable n h B Λ L H).sub intervalIntegrable_const

theorem weighted_effectiveLogShift_integrable (n : ℕ) (h : Fin n → ℝ) (B Λ L H : ℝ) :
    IntervalIntegrable (fun y => Real.exp (Silver.nu*y)*(effectiveRankLog n h B Λ y-Real.log Λ)) volume L H := by
  have he : Continuous (fun y : ℝ => Real.exp (Silver.nu*y)) := by fun_prop
  exact (effectiveLogShift_integrable n h B Λ L H).continuousOn_mul he.continuousOn

theorem weighted_effectiveLogPositive_integrable (n : ℕ) (h : Fin n → ℝ) (B Λ L H : ℝ) :
    IntervalIntegrable (fun y => Real.exp (Silver.nu*y)*max (effectiveRankLog n h B Λ y-Real.log Λ) 0) volume L H := by
  have hi := effectiveLogShift_integrable n h B Λ L H
  have hp : IntervalIntegrable (fun y => max (effectiveRankLog n h B Λ y-Real.log Λ) 0) volume L H :=
    ⟨hi.1.pos_part,hi.2.pos_part⟩
  have he : Continuous (fun y : ℝ => Real.exp (Silver.nu*y)) := by fun_prop
  exact hp.continuousOn_mul he.continuousOn

end
end SilverAudit.Bands
