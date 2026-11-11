-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RefinementBudgetFinite

namespace SilverAudit.Bands
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2400000

def thresholdState (n : ℕ) (h : Fin n → ℝ) (B : ℝ) (F : ℕ → ℝ) (y : ℝ) : ℝ :=
  F (effectiveRankCount n h B y)

theorem thresholdState_global (n : ℕ) (h : Fin n → ℝ) (B y : ℝ) (F : ℕ → ℝ) :
    thresholdState n h B F y=F 0-
      ∑ i : Fin n,if B < rankedValue n h i ∧ y < Real.log (rankedValue n h i-B)
        then F i.val-F (i.val+1) else 0 := by
  have hh := sum_rank_between_differences n 0 (effectiveRankCount n h B y) (Nat.zero_le _)
    (strictRankCount_le n h (B+Real.exp y)) F
  simp only [Nat.zero_le,true_and,effectiveRankCount_lt_iff] at hh
  dsimp only [thresholdState]
  linarith

theorem thresholdState_integrable (n : ℕ) (h : Fin n → ℝ) (B L H : ℝ) (F : ℕ → ℝ) :
    IntervalIntegrable (thresholdState n h B F) volume L H := by
  classical
  have hs : ∀ i : Fin n,IntervalIntegrable
      (fun y => if B < rankedValue n h i ∧ y < Real.log (rankedValue n h i-B)
        then F i.val-F (i.val+1) else 0) volume L H := by
    intro i
    by_cases hi : B < rankedValue n h i
    · have hh : IntervalIntegrable ((Iio (Real.log (rankedValue n h i-B))).indicator
          (fun _ => F i.val-F (i.val+1))) volume L H :=
        ⟨(intervalIntegrable_const.1).indicator measurableSet_Iio,
          (intervalIntegrable_const.2).indicator measurableSet_Iio⟩
      apply hh.congr
      intro y hy
      simp only [Set.indicator,mem_Iio,hi,true_and]
    · simp only [hi,false_and,if_false]
      exact intervalIntegrable_const
  have hsum : IntervalIntegrable (fun y => ∑ i : Fin n,
      if B < rankedValue n h i ∧ y < Real.log (rankedValue n h i-B)
        then F i.val-F (i.val+1) else 0) volume L H := by
    apply (IntervalIntegrable.sum Finset.univ (fun i hi => hs i)).congr
    intro y hy
    simp only [Finset.sum_apply]
  have hi := (intervalIntegrable_const (c := F 0) (μ := volume) (a := L) (b := H)).sub hsum
  apply hi.congr
  intro y hy
  exact (thresholdState_global n h B y F).symm

theorem weighted_thresholdState_integrable (n : ℕ) (h : Fin n → ℝ) (B L H : ℝ) (F : ℕ → ℝ) :
    IntervalIntegrable (fun y => Real.exp (Silver.nu*y)*thresholdState n h B F y) volume L H := by
  have he : Continuous (fun y : ℝ => Real.exp (Silver.nu*y)) := by fun_prop
  exact (thresholdState_integrable n h B L H F).continuousOn_mul he.continuousOn

/-- The density-weighted count appearing in every per-gap error is controlled
by the actual pointwise rank envelope. -/
theorem effective_count_weight_bound (n K : ℕ) (B W y : ℝ) (hB : 0 ≤ B) (hK : 1 ≤ K)
    (hcount : (K : ℝ)*(B+Real.exp y)^Silver.nu ≤ W) :
    Real.exp (Silver.nu*y)*((K : ℝ)+1) ≤ 2*W := by
  have hp : Real.exp (Silver.nu*y) ≤ (B+Real.exp y)^Silver.nu := by
    rw [mul_comm Silver.nu y,Real.exp_mul]
    exact Real.rpow_le_rpow (Real.exp_nonneg _) (by linarith) Silver.nu_positive.le
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hbase : (B+Real.exp y)^Silver.nu ≤ W := by
    have hnonneg := Real.rpow_nonneg (by linarith [Real.exp_nonneg y] : 0 ≤ B+Real.exp y) Silver.nu
    have hm := mul_le_mul_of_nonneg_right hK1 hnonneg
    linarith
  have hm := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg K (α := ℝ))
  linarith

end
end SilverAudit.Bands
