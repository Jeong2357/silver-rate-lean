-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RankCappedTail

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 1800000

theorem mixed_power_weight_bound (x a C W κ : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a)
    (hC : 0 < C) (hW : 0 < W) (hκ : 0 ≤ κ) (hweight : x*a^Silver.nu ≤ κ*W) :
    x^(1-Silver.nu)*(C*W*a^(1-Silver.nu))^Silver.nu ≤ C^Silver.nu*κ^(1-Silver.nu)*W := by
  have hν : 0 ≤ 1-Silver.nu := by linarith [Silver.nu_lt_one]
  have heq : x^(1-Silver.nu)*(C*W*a^(1-Silver.nu))^Silver.nu=
      C^Silver.nu*W^Silver.nu*(x*a^Silver.nu)^(1-Silver.nu) := by
    rw [Real.mul_rpow (mul_nonneg hC.le hW.le) (Real.rpow_nonneg ha _),Real.mul_rpow hC.le hW.le,
      Real.mul_rpow hx (Real.rpow_nonneg ha _),← Real.rpow_mul ha,← Real.rpow_mul ha]
    rw [show (1-Silver.nu)*Silver.nu=Silver.nu*(1-Silver.nu) by ring]
    ring
  rw [heq]
  have hm := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (mul_nonneg hx (Real.rpow_nonneg ha _)) hweight hν)
    (mul_nonneg (Real.rpow_nonneg hC.le Silver.nu) (Real.rpow_nonneg hW.le Silver.nu))
  have hlast : C^Silver.nu*W^Silver.nu*(κ*W)^(1-Silver.nu)=C^Silver.nu*κ^(1-Silver.nu)*W := by
    rw [Real.mul_rpow hκ hW.le]
    have hw : W^Silver.nu*W^(1-Silver.nu)=W := by rw [← Real.rpow_add hW]; ring_nf; rw [Real.rpow_one]
    calc
      _ = C^Silver.nu*κ^(1-Silver.nu)*(W^Silver.nu*W^(1-Silver.nu)) := by ring
      _ = _ := by rw [hw]
  exact hm.trans_eq hlast

/-- At a rank where j*a_j^nu is small, the actual padded mass potential is
small relative to W, apart from the explicit pad and terminal terms. -/
theorem rank_potential_at_small_weight (n K : ℕ) (h : Fin n → ℝ) (B Λ W κ : ℝ)
    (hK : K<n) (hB : 0 ≤ B) (hΛ : 0 ≤ Λ) (hW : 0 < W) (hκ : 0 ≤ κ)
    (hbig : ∀ i : Fin n, i.val<K → 2 < rankedValue n h i)
    (henv : ∀ i : Fin n, K ≤ i.val → ((i.val : ℝ)+1)*(rankedValue n h i)^Silver.nu ≤ W)
    (hweight : ((K : ℝ)+1)*(rankedValue n h ⟨K,hK⟩)^Silver.nu ≤ κ*W) :
    rankPaddedPotential n h K B Λ ≤
      (2+Problem.silverExponent/(Problem.silverExponent-1))^Silver.nu*κ^(1-Silver.nu)*W+
        ((K : ℝ)+1)*B^Silver.nu+Λ^Silver.nu := by
  let C := 2+Problem.silverExponent/(Problem.silverExponent-1)
  have hC : 0 < C := by dsimp [C]; have := silverExponent_gt_one; positivity
  have hpotential := rankPaddedPotential_upper n K h B Λ hK.le hbig hB hΛ
  have htail := rank_tail_at_cutoff n K h W hK hW.le henv
  have htail0 : 0 ≤ ∑ j ∈ Finset.Ico K n,rankAt n (rankedValue n h) j := by
    apply Finset.sum_nonneg
    intro j hj
    rw [rankAt,dif_pos (Finset.mem_Ico.mp hj).2]
    exact rankedValue_nonnegative _ _ _
  have hpow := Real.rpow_le_rpow htail0 htail Silver.nu_positive.le
  have hm := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (by positivity : 0 ≤ (K : ℝ)+1) (1-Silver.nu))
  have hcollapse := mixed_power_weight_bound ((K : ℝ)+1) (rankedValue n h ⟨K,hK⟩) C W κ
    (by positivity) (rankedValue_nonnegative _ _ _) hC hW hκ hweight
  dsimp only [C] at hcollapse
  nlinarith

end
end SilverAudit.Bands
