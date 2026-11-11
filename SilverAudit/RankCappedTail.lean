-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CappedRankSeries

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 1800000

theorem rank_capped_tail (n K : ℕ) (a : Fin n → ℝ) (W cap : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hcap0 : 0 < cap) (hcapW : cap^Silver.nu ≤ W)
    (hcap : ∀ i : Fin n, K ≤ i.val → a i ≤ cap)
    (hW : ∀ i : Fin n, K ≤ i.val → ((i.val : ℝ)+1)*(a i)^Silver.nu ≤ W) :
    (∑ j ∈ Finset.Ico K n,rankAt n a j) ≤
      (2+Problem.silverExponent/(Problem.silverExponent-1))*W*cap^(1-Silver.nu) := by
  let f : ℕ → ℝ := fun j => if K ≤ j then rankAt n a j else 0
  have hW0 : 0 ≤ W := (Real.rpow_pos_of_pos hcap0 Silver.nu).le.trans hcapW
  have hfCap : ∀ j < n, f j ≤ cap := by
    intro j hj
    by_cases hKj : K ≤ j
    · simpa only [f,if_pos hKj,rankAt,dif_pos hj] using hcap ⟨j,hj⟩ hKj
    · simp only [f,if_neg hKj]
      exact hcap0.le
  have hfEnv : ∀ j < n, f j ≤ W^Problem.silverExponent*((j : ℝ)+1)^(-Problem.silverExponent) := by
    intro j hj
    by_cases hKj : K ≤ j
    · simp only [f,if_pos hKj,rankAt,dif_pos hj]
      exact rank_point_bound (a ⟨j,hj⟩) ((j : ℝ)+1) W (ha _) (by positivity) (hW ⟨j,hj⟩ hKj)
    · simp only [f,if_neg hKj]
      exact mul_nonneg (Real.rpow_nonneg hW0 _) (Real.rpow_nonneg (by positivity) _)
  have hs : (∑ j ∈ Finset.range n,f j)=∑ j ∈ Finset.Ico K n,rankAt n a j := by
    calc
      (∑ j ∈ Finset.range n,f j)=∑ j ∈ Finset.Ico K n,f j := by
        symm
        apply Finset.sum_subset
        · intro j hj
          exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
        · intro j hj hnot
          have hn := Finset.mem_range.mp hj
          have hKj : ¬K ≤ j := fun hh => hnot (Finset.mem_Ico.mpr ⟨hh,hn⟩)
          simp [f,hKj]
      _ = _ := Finset.sum_congr rfl (fun j hj => if_pos (Finset.mem_Ico.mp hj).1)
  rw [← hs]
  exact capped_rank_series n f cap W hcap0 hcapW hfCap hfEnv

/-- The full capped tail estimate at any ranked cutoff, including a zero step. -/
theorem rank_tail_at_cutoff (n K : ℕ) (h : Fin n → ℝ) (W : ℝ) (hK : K<n) (hW0 : 0 ≤ W)
    (hW : ∀ i : Fin n, K ≤ i.val → ((i.val : ℝ)+1)*(rankedValue n h i)^Silver.nu ≤ W) :
    (∑ j ∈ Finset.Ico K n,rankAt n (rankedValue n h) j) ≤
      (2+Problem.silverExponent/(Problem.silverExponent-1))*W*(rankedValue n h ⟨K,hK⟩)^(1-Silver.nu) := by
  have ha0 := rankedValue_nonnegative n h ⟨K,hK⟩
  by_cases ha : rankedValue n h ⟨K,hK⟩=0
  · rw [ha,Real.zero_rpow (by linarith [Silver.nu_lt_one] : 1-Silver.nu ≠ 0),mul_zero]
    apply Finset.sum_nonpos
    intro j hj
    have hjn := (Finset.mem_Ico.mp hj).2
    rw [rankAt,dif_pos hjn]
    have hm := rankedValue_antitone n h (show (⟨K,hK⟩ : Fin n) ≤ ⟨j,hjn⟩ from (Finset.mem_Ico.mp hj).1)
    rw [ha] at hm
    exact hm
  · have hap : 0 < rankedValue n h ⟨K,hK⟩ := lt_of_le_of_ne ha0 (Ne.symm ha)
    have hcapW : (rankedValue n h ⟨K,hK⟩)^Silver.nu ≤ W := by
      have hh := hW ⟨K,hK⟩ le_rfl
      have hp := Real.rpow_nonneg ha0 Silver.nu
      have hk0 : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
      nlinarith [mul_nonneg hk0 hp]
    exact rank_capped_tail n K (rankedValue n h) W (rankedValue n h ⟨K,hK⟩)
      (rankedValue_nonnegative n h) hap hcapW
      (fun i hi => rankedValue_antitone n h (show (⟨K,hK⟩ : Fin n) ≤ i from hi)) hW

end
end SilverAudit.Bands
