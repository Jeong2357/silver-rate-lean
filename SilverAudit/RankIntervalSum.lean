-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ScaledWindowBudget

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 2000000

theorem sum_rank_interval {A : Type*} [AddCommMonoid A] (n a m : ℕ) (ham : a+m<n) (f : ℕ → A) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => a ≤ i.val ∧ i.val ≤ a+m),f i.val)=
      ∑ j ∈ Finset.range (m+1),f (a+j) := by
  classical
  apply Finset.sum_bij (fun i hi => i.val-a)
  · intro i hi
    obtain ⟨hiA,hiB⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_range.mpr (by omega)
  · intro i hi j hj heq
    obtain ⟨hiA,hiB⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨hjA,hjB⟩ := (Finset.mem_filter.mp hj).2
    apply Fin.ext
    omega
  · intro j hj
    have hjm : j<m+1 := Finset.mem_range.mp hj
    have hij : a+j<n := by omega
    refine ⟨⟨a+j,hij⟩,?_,?_⟩
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,by change a ≤ a+j ∧ a+j ≤ a+m; omega⟩
    · change a+j-a=j
      omega
  · intro i hi
    have hiA := (Finset.mem_filter.mp hi).2.1
    congr 1
    omega

theorem rankPaddedWeight_positive_part (n K : ℕ) (h : Fin n → ℝ) (B : ℝ) :
    rankPaddedWeight n (fun i => max (h i) 0) K B=rankPaddedWeight n h K B := by
  unfold rankPaddedWeight
  rw [rankedValue_positive_part]

end
end SilverAudit.Bands
