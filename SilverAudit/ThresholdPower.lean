-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RanksLemma

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 1800000

/-- A ranked prefix contains every step above theta and an initial segment
of the chronologically ordered ties at theta. -/
structure ThresholdPrefix (n : ℕ) (h : Fin n → ℝ) (θ : ℝ) (K : ℕ) : Prop where
  length_le : K ≤ n
  selected_ge : ∀ i : Fin n, i.val<K → θ ≤ rankedValue n h i
  remaining_le : ∀ i : Fin n, K ≤ i.val → rankedValue n h i ≤ θ

theorem threshold_rank_count (n a K : ℕ) (h : Fin n → ℝ) (θ W : ℝ)
    (hθ : 0 ≤ θ) (hT : ThresholdPrefix n h θ K) (haK : a<K)
    (henv : ∀ i : Fin n, a ≤ i.val → ((i.val : ℝ)+1)*(rankedValue n h i)^Silver.nu ≤ W) :
    (K : ℝ)*θ^Silver.nu ≤ W := by
  have hK0 : 0 < K := by omega
  have hi : K-1<n := by have := hT.length_le; omega
  have hiK : K-1<K := by omega
  have hge := hT.selected_ge ⟨K-1,hi⟩ hiK
  have hmax := henv ⟨K-1,hi⟩ (by change a ≤ K-1; omega)
  have hpow := Real.rpow_le_rpow hθ hge Silver.nu_positive.le
  have hidx : ((K-1 : ℕ) : ℝ)+1=K := by exact_mod_cast Nat.sub_add_cancel hK0
  rw [hidx] at hmax
  exact (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg K)).trans hmax

theorem threshold_rank_tail (n a K : ℕ) (h : Fin n → ℝ) (θ W : ℝ)
    (hθ : 0 < θ) (hT : ThresholdPrefix n h θ K) (haK : a<K)
    (henv : ∀ i : Fin n, a ≤ i.val → ((i.val : ℝ)+1)*(rankedValue n h i)^Silver.nu ≤ W) :
    (∑ j ∈ Finset.Ico K n,rankAt n (rankedValue n h) j) ≤
      (2+Problem.silverExponent/(Problem.silverExponent-1))*W*θ^(1-Silver.nu) := by
  have hcount := threshold_rank_count n a K h θ W hθ.le hT haK henv
  have hK1 : 1 ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
  have hpow : 0 ≤ θ^Silver.nu := Real.rpow_nonneg hθ.le _
  have hθW : θ^Silver.nu ≤ W := by nlinarith
  exact rank_capped_tail n K (rankedValue n h) W θ (rankedValue_nonnegative n h) hθ hθW hT.remaining_le
    (fun i hi => henv i (by omega))

/-- The pointwise padded mass potential is O(W), including partial ties,
for the actual signed threshold cut. -/
theorem threshold_rank_potential (n a K : ℕ) (h : Fin n → ℝ) (θ B Λ W : ℝ)
    (hθ : 2 < θ) (hB : 0 ≤ B) (hBθ : B ≤ θ) (hΛ : 0 ≤ Λ) (hW : 0 < W)
    (hterminal : Λ^Silver.nu ≤ W) (hT : ThresholdPrefix n h θ K) (haK : a<K)
    (henv : ∀ i : Fin n, a ≤ i.val → ((i.val : ℝ)+1)*(rankedValue n h i)^Silver.nu ≤ W) :
    rankPaddedPotential n h K B Λ ≤
      ((2+Problem.silverExponent/(Problem.silverExponent-1))^Silver.nu*(2 : ℝ)^(1-Silver.nu)+3)*W := by
  have hθ0 : 0 < θ := by linarith
  have hcount := threshold_rank_count n a K h θ W hθ0.le hT haK henv
  have htail := threshold_rank_tail n a K h θ W hθ0 hT haK henv
  have hK1 : 1 ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
  have hθpow : 0 ≤ θ^Silver.nu := Real.rpow_nonneg hθ0.le _
  have hweight : ((K : ℝ)+1)*θ^Silver.nu ≤ 2*W := by nlinarith
  have hbig : ∀ i : Fin n, i.val<K → 2 < rankedValue n h i := fun i hi => hθ.trans_le (hT.selected_ge i hi)
  have hpotential := rankPaddedPotential_upper n K h B Λ hT.length_le hbig hB hΛ
  have htail0 : 0 ≤ ∑ j ∈ Finset.Ico K n,rankAt n (rankedValue n h) j := by
    apply Finset.sum_nonneg
    intro j hj
    rw [rankAt,dif_pos (Finset.mem_Ico.mp hj).2]
    exact rankedValue_nonnegative _ _ _
  have hpower := Real.rpow_le_rpow htail0 htail Silver.nu_positive.le
  have hm := mul_le_mul_of_nonneg_left hpower (Real.rpow_nonneg (by positivity : 0 ≤ (K : ℝ)+1) (1-Silver.nu))
  let C := 2+Problem.silverExponent/(Problem.silverExponent-1)
  have hC : 0 < C := by have := silverExponent_gt_one; dsimp [C]; positivity
  have hcollapse := mixed_power_weight_bound ((K : ℝ)+1) θ C W 2 (by positivity) hθ0.le hC hW (by norm_num) hweight
  have hpad := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hB hBθ Silver.nu_positive.le) (by positivity : 0 ≤ (K : ℝ)+1)
  dsimp only [C] at hcollapse
  nlinarith

end
end SilverAudit.Bands
