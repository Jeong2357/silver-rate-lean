-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.JointBadLemma

namespace SilverAudit.Bands
open Set
noncomputable section
set_option maxHeartbeats 3400000

theorem ScheduleTree.above_threshold_card (T : ScheduleTree) (hT : T.Cartesian)
    (S : Finset (List Bool)) (θ : ℝ) (hS : S ⊆ T.vertexPaths)
    (hstep : ∀ p ∈ S,θ<T.vertexValue p) :
    S.card ≤ strictRankCount T.schedule.length (fun j => T.schedule[j.val]) θ := by
  classical
  have hh := Finset.card_le_card_of_injOn T.vertexRank
    (s:=S) (t:=Finset.range (strictRankCount T.schedule.length (fun j => T.schedule[j.val]) θ)) ?_ ?_
  · simpa only [Finset.card_range] using hh
  · intro p hp
    apply Finset.mem_range.mpr
    exact (strictRankCount_lt_iff T.schedule.length (fun j => T.schedule[j.val]) θ
      ⟨T.vertexRank p,T.vertexRank_lt p (hS hp)⟩).mpr (by rw [T.vertexRank_value hT p (hS hp)]; exact hstep p hp)
  · intro p hp q hq heq
    exact T.vertexRank_injective (hS hp) (hS hq) heq

/-- A layer of fixed effective logarithmic width costs O(W). Moving the
counting threshold down by a factor of two includes every lower-end tie. -/
theorem ScheduleTree.threshold_layer_weight (T : ScheduleTree) (hT : T.Cartesian)
    (S : Finset (List Bool)) (B l L W : ℝ) (hB : 0 ≤ B) (hS : S ⊆ T.vertexPaths)
    (hlayer : ∀ p ∈ S,B<T.vertexValue p ∧ Real.log (T.vertexValue p-B) ∈ Icc l (l+L))
    (hcount : (strictRankCount T.schedule.length (fun j => T.schedule[j.val]) (B+Real.exp l/2) : ℝ)*
      (B+Real.exp l/2)^Silver.nu ≤ W) :
    (∑ p ∈ S,T.effectiveWeight B p) ≤ (2*Real.exp L)^Silver.nu*W := by
  let θ := B+Real.exp l/2
  let K := strictRankCount T.schedule.length (fun j => T.schedule[j.val]) θ
  have hθ : 0<θ := by dsimp [θ]; linarith [Real.exp_pos l]
  have hselected : ∀ p ∈ S,θ<T.vertexValue p := by
    intro p hp
    have hh := hlayer p hp
    have hlow := (Real.le_log_iff_exp_le (sub_pos.mpr hh.1)).mp hh.2.1
    dsimp only [θ]
    linarith [Real.exp_pos l]
  have hcard := T.above_threshold_card hT S θ hS hselected
  have hcardR : (S.card : ℝ) ≤ K := by exact_mod_cast hcard
  have hmass : ∀ p ∈ S,max (T.vertexValue p-B) 0 ≤ (2*Real.exp L)*θ := by
    intro p hp
    have hh := hlayer p hp
    have hhi := (Real.log_le_iff_le_exp (sub_pos.mpr hh.1)).mp hh.2.2
    have hpad : Real.exp l ≤ 2*θ := by dsimp only [θ]; linarith
    have hm := mul_le_mul_of_nonneg_right hpad (Real.exp_nonneg L)
    rw [Real.exp_add] at hhi
    rw [max_eq_left (sub_nonneg.mpr hh.1.le)]
    nlinarith only [hhi,hm]
  have hprice : 0 ≤ ((2*Real.exp L)*θ)^Silver.nu := Real.rpow_nonneg (by positivity) _
  calc
    _ ≤ ∑ _p ∈ S,((2*Real.exp L)*θ)^Silver.nu :=
      Finset.sum_le_sum (fun p hp => Real.rpow_le_rpow (le_max_right _ _) (hmass p hp) Silver.nu_positive.le)
    _ = (S.card : ℝ)*((2*Real.exp L)*θ)^Silver.nu := by simp
    _ ≤ (K : ℝ)*((2*Real.exp L)*θ)^Silver.nu := mul_le_mul_of_nonneg_right hcardR hprice
    _ = (2*Real.exp L)^Silver.nu*((K : ℝ)*θ^Silver.nu) := by
      rw [Real.mul_rpow (by positivity) hθ.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcount (Real.rpow_nonneg (by positivity) _)

end
end SilverAudit.Bands
