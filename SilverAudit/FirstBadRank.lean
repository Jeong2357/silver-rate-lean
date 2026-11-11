-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RankAbelEnvelope

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 1800000

/-- The first rank below kappa*W always exists after adjoining the zero
sentinel at n. It lies strictly after the maximizing rank. -/
theorem first_bad_rank (n a : ℕ) (v : Fin n → ℝ) (W κ : ℝ) (ha : a<n)
    (hW : 0 < W) (hκ : 0 < κ) (hκ1 : κ < 1) (hpeak : ((a : ℝ)+1)*(v ⟨a,ha⟩)^Silver.nu=W) :
    ∃ K : ℕ, a<K ∧ K ≤ n ∧ ((K : ℝ)+1)*(rankAt n v K)^Silver.nu < κ*W ∧
      ∀ i : ℕ, a ≤ i → i<K → κ*W ≤ ((i : ℝ)+1)*(rankAt n v i)^Silver.nu := by
  classical
  have hex : ∃ K : ℕ, a ≤ K ∧ ((K : ℝ)+1)*(rankAt n v K)^Silver.nu < κ*W := by
    refine ⟨n,ha.le,?_⟩
    rw [rankAt,dif_neg (lt_irrefl n),Real.zero_rpow Silver.nu_positive.ne',mul_zero]
    exact mul_pos hκ hW
  let K := Nat.find hex
  have hs := Nat.find_spec hex
  have hKa : a ≤ K := hs.1
  have hKn : K ≤ n := Nat.find_min' hex (by
    refine ⟨ha.le,?_⟩
    rw [rankAt,dif_neg (lt_irrefl n),Real.zero_rpow Silver.nu_positive.ne',mul_zero]
    exact mul_pos hκ hW)
  have hbad : ((K : ℝ)+1)*(rankAt n v K)^Silver.nu < κ*W := hs.2
  have hstrict : a<K := by
    by_contra hn
    have heq : K=a := by omega
    rw [heq,rankAt,dif_pos ha,hpeak] at hbad
    nlinarith
  refine ⟨K,hstrict,hKn,hbad,?_⟩
  intro i hai hi
  by_contra hlt
  exact Nat.find_min hex hi ⟨hai,lt_of_not_ge hlt⟩

/-- The potential upper bound also holds at the terminal zero sentinel. -/
theorem rank_potential_at_small_weight_extended (n K : ℕ) (h : Fin n → ℝ) (B Λ W κ : ℝ)
    (hK : K ≤ n) (hB : 0 ≤ B) (hΛ : 0 ≤ Λ) (hW : 0 < W) (hκ : 0 ≤ κ)
    (hbig : ∀ i : Fin n, i.val<K → 2 < rankedValue n h i)
    (henv : ∀ i : Fin n, K ≤ i.val → ((i.val : ℝ)+1)*(rankedValue n h i)^Silver.nu ≤ W)
    (hweight : ((K : ℝ)+1)*(rankAt n (rankedValue n h) K)^Silver.nu ≤ κ*W) :
    rankPaddedPotential n h K B Λ ≤
      (2+Problem.silverExponent/(Problem.silverExponent-1))^Silver.nu*κ^(1-Silver.nu)*W+
      ((K : ℝ)+1)*B^Silver.nu+Λ^Silver.nu := by
  by_cases hKn : K<n
  · rw [rankAt,dif_pos hKn] at hweight
    exact rank_potential_at_small_weight n K h B Λ W κ hKn hB hΛ hW hκ hbig henv hweight
  · have heq : K=n := by omega
    subst K
    have hp := rankPaddedPotential_upper n n h B Λ le_rfl hbig hB hΛ
    simp only [Finset.Ico_self,Finset.sum_empty,Real.zero_rpow Silver.nu_positive.ne',mul_zero,zero_add] at hp
    have hpos : 0 ≤ (2+Problem.silverExponent/(Problem.silverExponent-1))^Silver.nu*κ^(1-Silver.nu)*W := by
      have hp1 := silverExponent_gt_one
      positivity
    linarith

end
end SilverAudit.Bands
