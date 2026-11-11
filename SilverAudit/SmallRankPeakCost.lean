-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ExponentialRankBound

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 1800000

/-- A bounded weak rank norm after the exponential prefix forces an actual
cut cost O(lambda), uniformly over its length and the prefix size. -/
theorem small_rank_peak_cost (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (h : Fin n → ℝ) (W : ℝ),
      4 ≤ (n : ℝ)^Problem.silverExponent → 0 ≤ W → W ≤ A*n →
      (∀ i : Fin n, rankPrefixLength n (rankedValue n h) ((n : ℝ)^Problem.silverExponent) ε ≤ i.val →
        ((i.val : ℝ)+1)*(rankedValue n h i)^Silver.nu ≤ W) →
      minimumValue n (fun i => max (h i) 0) ((n : ℝ)^Problem.silverExponent) ≤ C*(n : ℝ)^Problem.silverExponent := by
  let p := Problem.silverExponent
  let B := (p/(p-1))*A^p
  have hB : 0 < B := mul_pos (div_pos silverExponent_positive (by linarith [silverExponent_gt_one])) (Real.rpow_pos_of_pos hA p)
  obtain ⟨C,hC,huniform⟩ := uniform_prefix_cost B ε hB.le hε
  let D := (ArcCost.phi 0+2)*(2+B)
  have hφ := ArcCost.phi_positive 0 (by norm_num)
  have hD : 0 < D := mul_pos (by linarith) (by linarith)
  refine ⟨max C D,lt_max_of_lt_left hC,fun n h W hpad hW0 hWA hW => ?_⟩
  let Λ := (n : ℝ)^p
  have hΛ : 4 ≤ Λ := hpad
  have hΛ0 : 0 < Λ := by linarith
  let K := rankPrefixLength n (rankedValue n h) Λ ε
  have hKn := rankPrefixLength_le n (rankedValue n h) Λ ε
  have hWp : W^p ≤ A^p*Λ := by
    have hh := Real.rpow_le_rpow hW0 hWA silverExponent_positive.le
    rw [Real.mul_rpow hA.le (Nat.cast_nonneg n)] at hh
    exact hh
  have hbase : 1 ≤ (K : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) K]
  have hdecay : ((K : ℝ)+1)^(1-p) ≤ 1 := by
    have hh := Real.rpow_le_rpow_of_exponent_le hbase (show 1-p ≤ 0 by linarith [silverExponent_gt_one])
    simpa only [Real.rpow_zero] using hh
  let M := (p/(p-1))*W^p*((K : ℝ)+1)^(1-p)
  have hcoeff : 0 ≤ p/(p-1) := div_nonneg silverExponent_positive.le (by linarith [silverExponent_gt_one])
  have hM0 : 0 ≤ M := mul_nonneg (mul_nonneg hcoeff (Real.rpow_nonneg hW0 _)) (Real.rpow_nonneg (by positivity) _)
  have hMB : M ≤ B*Λ := by
    have hh := mul_le_mul_of_nonneg_left hdecay (mul_nonneg hcoeff (Real.rpow_nonneg hW0 p))
    have hh' := mul_le_mul_of_nonneg_left hWp hcoeff
    dsimp only [M,B]
    nlinarith
  by_cases hK0 : K=0
  · have htail := rank_tail_bound n 0 (rankedValue n h) W (rankedValue_nonnegative n h) hW0
      (fun i _ => hW i (by change K ≤ i.val; rw [hK0]; exact Nat.zero_le i.val))
    norm_num only [Nat.Ico_zero_eq_range,Nat.cast_zero,zero_add,Real.one_rpow,mul_one] at htail
    rw [← rank_total_mass] at htail
    have hmass : positiveMass (List.ofFn h) ≤ B*Λ := by
      have hh := mul_le_mul_of_nonneg_left hWp hcoeff
      dsimp only [B]
      nlinarith
    have hm := minimumValue_le_cost n (fun i => max (h i) 0) (fun _ => false) Λ
      (fun i => le_max_right _ _) (by linarith) (eligible_empty _ _)
    rw [realCutCost_empty,zero_add] at hm
    have hsum : (List.ofFn (fun i => max (h i) 0)).sum=positiveMass (List.ofFn h) := by
      simp [positiveMass,List.map_ofFn,Function.comp_def]
    rw [hsum] at hm
    have hupper := ArcCost.phi_upper_increment 0 (positiveMass (List.ofFn h)+Λ) le_rfl
      (add_nonneg (positiveMass_nonneg _) hΛ0.le)
    rw [zero_add] at hupper
    have hφmult := mul_nonneg hφ.le hΛ0.le
    have hBmult := mul_nonneg hB.le hΛ0.le
    have hDΛ : minimumValue n (fun i => max (h i) 0) Λ ≤ D*Λ := by dsimp only [D]; nlinarith
    exact hDΛ.trans (mul_le_mul_of_nonneg_right (le_max_right C D) hΛ0.le)
  · have hKpos : 0 < K := Nat.pos_of_ne_zero hK0
    have hcost := rank_prefix_cost_bound n K h Λ ε W hKpos le_rfl hΛ hε.le hW0 hW
    have hbig : ∀ i : Fin n, i.val<K → 2 < rankedValue n h i := by
      intro i hi
      have hv := rankPrefix_before n (rankedValue n h) Λ ε i hi
      have he : 1 ≤ Real.exp (ε*((i.val : ℝ)+1)) := Real.one_le_exp_iff.mpr (mul_nonneg hε.le (by positivity))
      have hh := mul_le_mul_of_nonneg_left he hΛ0.le
      linarith
    have hm := minimumValue_le_cost n (fun i => max (h i) 0) (rankMask n h K) Λ
      (fun i => le_max_right _ _) hΛ0.le ((eligible_positive_part n h _).mpr (rankMask_eligible n K h hbig))
    have hfinal := huniform K Λ M hKpos (by linarith) hM0 hMB
    exact (hm.trans (hcost.trans hfinal)).trans (mul_le_mul_of_nonneg_right (le_max_left C D) hΛ0.le)

end
end SilverAudit.Bands
