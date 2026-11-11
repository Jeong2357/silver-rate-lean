-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ThresholdPointwise

namespace SilverAudit.Bands
open Set
noncomputable section
set_option maxHeartbeats 2200000

theorem rank_count_bound (n : ℕ) (S : Finset (Fin n)) (w : Fin n → ℝ) (t W : ℝ)
    (ht : 0 < t) (hW : 0 ≤ W) (hmin : ∀ i ∈ S,t ≤ w i)
    (henv : ∀ i ∈ S,((i.val : ℝ)+1)*w i ≤ W) : (S.card : ℝ)*t ≤ W := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨j,hj,hmax⟩ := Finset.exists_mem_eq_sup' hS (fun i : Fin n => i.val)
    have hindices : S.image Fin.val ⊆ Finset.range (j.val+1) := by
      intro q hq
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
      apply Finset.mem_range.mpr
      have hh : i.val ≤ j.val := by rw [← hmax]; exact Finset.le_sup' _ hi
      omega
    have hcard := Finset.card_le_card hindices
    rw [Finset.card_image_of_injective _ Fin.val_injective,Finset.card_range] at hcard
    have hcardR : (S.card : ℝ) ≤ (j.val : ℝ)+1 := by exact_mod_cast hcard
    have h1 := mul_le_mul_of_nonneg_right hcardR ht.le
    have h2 := mul_le_mul_of_nonneg_left (hmin j hj) (by positivity : 0 ≤ (j.val : ℝ)+1)
    exact h1.trans (h2.trans (henv j hj))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS,Finset.card_empty,Nat.cast_zero,zero_mul]
    exact hW

/-- A finite logarithmic-window weight budget from the actual weak rank
envelope. Unit bins avoid assuming a layer-cake integral identity. -/
theorem logarithmic_rank_window_bound (n : ℕ) (S : Finset (Fin n)) (y : Fin n → ℝ) (L H W : ℝ)
    (hLH : L ≤ H) (hW : 0 ≤ W) (hy : ∀ i ∈ S,y i ∈ Icc L H)
    (henv : ∀ i ∈ S,((i.val : ℝ)+1)*Real.exp (Silver.nu*y i) ≤ W) :
    (∑ i ∈ S,Real.exp (Silver.nu*y i)) ≤ Real.exp Silver.nu*W*(H-L+1) := by
  classical
  let N := Nat.floor (H-L)+1
  let bin : Fin n → ℕ := fun i => Nat.floor (y i-L)
  have hmaps : ∀ i ∈ S,bin i ∈ Finset.range N := by
    intro i hi
    have hh := Nat.floor_mono (show y i-L ≤ H-L by linarith [(hy i hi).2])
    exact Finset.mem_range.mpr (by dsimp [bin,N]; omega)
  have hbin : ∀ b ∈ Finset.range N,
      (∑ i ∈ S.filter (fun i => bin i=b),Real.exp (Silver.nu*y i)) ≤ Real.exp Silver.nu*W := by
    intro b hb
    let T := S.filter (fun i => bin i=b)
    let low := Real.exp (Silver.nu*(L+(b : ℝ)))
    let high := Real.exp (Silver.nu*(L+(b : ℝ)+1))
    have hlo : ∀ i ∈ T,low ≤ Real.exp (Silver.nu*y i) := by
      intro i hi
      obtain ⟨hiS,hib⟩ := Finset.mem_filter.mp hi
      have hfloor := Nat.floor_le (show 0 ≤ y i-L by linarith [(hy i hiS).1])
      change Nat.floor (y i-L)=b at hib
      rw [hib] at hfloor
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) Silver.nu_positive.le)
    have hhi : ∀ i ∈ T,Real.exp (Silver.nu*y i) ≤ high := by
      intro i hi
      obtain ⟨hiS,hib⟩ := Finset.mem_filter.mp hi
      have hfloor := Nat.lt_floor_add_one (y i-L)
      change Nat.floor (y i-L)=b at hib
      rw [hib] at hfloor
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) Silver.nu_positive.le)
    have hc := rank_count_bound n T (fun i => Real.exp (Silver.nu*y i)) low W (Real.exp_pos _) hW hlo
      (fun i hi => henv i (Finset.mem_filter.mp hi).1)
    have hsum := Finset.sum_le_sum hhi
    simp only [Finset.sum_const,nsmul_eq_mul] at hsum
    have heq : high=Real.exp Silver.nu*low := by
      dsimp only [high,low]
      rw [← Real.exp_add]
      congr 1
      ring
    rw [heq] at hsum
    have hm := mul_le_mul_of_nonneg_left hc (Real.exp_nonneg Silver.nu)
    change (∑ i ∈ T,Real.exp (Silver.nu*y i)) ≤ Real.exp Silver.nu*W
    nlinarith
  have hsum := Finset.sum_le_sum hbin
  rw [Finset.sum_fiberwise_of_maps_to hmaps] at hsum
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hsum
  have hN : (N : ℝ) ≤ H-L+1 := by
    have hh := Nat.floor_le (show 0 ≤ H-L by linarith)
    dsimp only [N]
    push_cast
    linarith
  have hm := mul_le_mul_of_nonneg_right hN (mul_nonneg (Real.exp_nonneg Silver.nu) hW)
  nlinarith

end
end SilverAudit.Bands
