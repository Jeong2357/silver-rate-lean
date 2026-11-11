-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GapCostBound

namespace SilverAudit.Bands
open Capacity
noncomputable section
set_option maxHeartbeats 1600000

theorem prod_fin_prefix {A : Type*} [CommMonoid A] (n K : ℕ) (hK : K ≤ n) (f : ℕ → A) :
    (∏ i : Fin n, if i.val<K then f i.val else 1)=∏ i ∈ Finset.range K, f i := by
  rw [Fin.prod_univ_eq_prod_range (fun i => if i<K then f i else 1) n]
  calc
    (∏ i ∈ Finset.range n, if i<K then f i else 1)=∏ i ∈ Finset.range K, if i<K then f i else 1 := by
      symm
      apply Finset.prod_subset (Finset.range_mono hK)
      intro i hi hnot
      simp only [Finset.mem_range] at hnot
      simp [hnot]
    _ = _ := Finset.prod_congr rfl (fun i hi => if_pos (Finset.mem_range.mp hi))

theorem rankMask_selected_prod (n K : ℕ) (h : Fin n → ℝ) (hK : K ≤ n)
    (hbig : ∀ i : Fin n, i.val<K → 2 < rankedValue n h i) (f : ℝ → ℝ) :
    ((selectedSteps n h (rankMask n h K)).map f).prod=
      ∏ i ∈ Finset.range K, f (rankAt n (rankedValue n h) i) := by
  rw [selectedSteps_prod_map,← Equiv.prod_comp (rankOrder n h)
    (fun i => if rankMask n h K i then f (h i) else 1)]
  simp only [rankMask,Equiv.symm_apply_apply,decide_eq_true_eq]
  have hf : (fun i : Fin n => if i.val<K then f (h (rankOrder n h i)) else 1)=
      (fun i => if i.val<K then f (rankAt n (rankedValue n h) i.val) else 1) := by
    funext i
    by_cases hi : i.val<K
    · have hv := hbig i hi
      have hpos : 0 ≤ h (rankOrder n h i) := by
        unfold rankedValue at hv
        rcases lt_max_iff.mp hv with hpos | hzero <;> linarith
      simp [hi,rankAt,i.isLt,rankedValue,max_eq_left hpos]
    · simp [hi]
  rw [hf,prod_fin_prefix n K hK (fun j => f (rankAt n (rankedValue n h) j))]

theorem sum_rank_numbers (K : ℕ) :
    (∑ j ∈ Finset.range K, ((j : ℝ)+1))=(K : ℝ)*((K : ℝ)+1)/2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ,ih]
    push_cast
    ring

/-- The exponential rank prefix yields its full quadratic exponential
factor in the actual checkpoint denominator product. -/
theorem rank_prefix_denominator (n K : ℕ) (h : Fin n → ℝ) (Λ ε : ℝ)
    (hK : K ≤ rankPrefixLength n (rankedValue n h) Λ ε) (hΛ : 4 ≤ Λ) (hε : 0 ≤ ε) :
    ∏ j ∈ Finset.range K, (Λ/2)*Real.exp (ε*((j : ℝ)+1)) ≤
      ∏ j ∈ Finset.range K, (rankAt n (rankedValue n h) j-2) := by
  have hKn : K ≤ n := hK.trans (rankPrefixLength_le _ _ _ _)
  apply Finset.prod_le_prod
  · intro j hj
    exact mul_nonneg (by linarith) (Real.exp_nonneg _)
  · intro j hj
    have hjK := Finset.mem_range.mp hj
    have hjn : j < n := hjK.trans_le hKn
    have hbefore := rankPrefix_before n (rankedValue n h) Λ ε ⟨j,hjn⟩ (hjK.trans_le hK)
    have hexp : 1 ≤ Real.exp (ε*((j : ℝ)+1)) := Real.one_le_exp_iff.mpr (mul_nonneg hε (by positivity))
    have hmul := mul_le_mul_of_nonneg_left hexp (by linarith : 0 ≤ Λ)
    rw [rankAt,dif_pos hjn]
    nlinarith

theorem exponential_rank_product (K : ℕ) (Λ ε : ℝ) :
    (∏ j ∈ Finset.range K, (Λ/2)*Real.exp (ε*((j : ℝ)+1)))=
      (Λ/2)^K*Real.exp (ε*(K : ℝ)*((K : ℝ)+1)/2) := by
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range,← Real.exp_sum,← Finset.mul_sum,sum_rank_numbers]
  congr 2
  ring

end
end SilverAudit.Bands
