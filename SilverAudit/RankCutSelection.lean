-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.SelectedCutMass

namespace SilverAudit.Bands
open Capacity
noncomputable section
set_option maxHeartbeats 1600000

theorem sum_fin_prefix {A : Type*} [AddCommMonoid A] (n K : ℕ) (hK : K ≤ n) (f : ℕ → A) :
    (∑ i : Fin n, if i.val<K then f i.val else 0)=∑ i ∈ Finset.range K, f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i<K then f i else 0) n]
  calc
    (∑ i ∈ Finset.range n, if i<K then f i else 0)=∑ i ∈ Finset.range K, if i<K then f i else 0 := by
      symm
      apply Finset.sum_subset (Finset.range_mono hK)
      intro i hi hnot
      simp only [Finset.mem_range] at hnot
      simp [hnot]
    _ = _ := Finset.sum_congr rfl (fun i hi => if_pos (Finset.mem_range.mp hi))

def rankMask (n : ℕ) (h : Fin n → ℝ) (K : ℕ) : Fin n → Bool :=
  fun i => decide (((rankOrder n h).symm i).val<K)

theorem rankMask_eligible (n K : ℕ) (h : Fin n → ℝ)
    (hbig : ∀ i : Fin n, i.val<K → 2 < rankedValue n h i) : Eligible n h (rankMask n h K) := by
  intro i hi
  have hri : ((rankOrder n h).symm i).val<K := by simpa [rankMask] using hi
  have hv := hbig ((rankOrder n h).symm i) hri
  simp only [rankedValue,Equiv.apply_symm_apply] at hv
  rcases lt_max_iff.mp hv with hpos | hzero
  · exact hpos
  · linarith

theorem rankMask_selected_length (n K : ℕ) (h : Fin n → ℝ) (hK : K ≤ n) :
    (selectedSteps n h (rankMask n h K)).length=K := by
  rw [selectedSteps_length,← Equiv.sum_comp (rankOrder n h)
    (fun i => if rankMask n h K i then (1 : ℕ) else 0)]
  simp only [rankMask,Equiv.symm_apply_apply,decide_eq_true_eq]
  rw [sum_fin_prefix n K hK (fun _ => (1 : ℕ))]
  simp

theorem rankMask_selected_sum (n K : ℕ) (h : Fin n → ℝ) (hK : K ≤ n)
    (hbig : ∀ i : Fin n, i.val<K → 2 < rankedValue n h i) :
    (selectedSteps n h (rankMask n h K)).sum=∑ i ∈ Finset.range K, rankAt n (rankedValue n h) i := by
  have hs : (selectedSteps n h (rankMask n h K)).sum=
      ∑ i : Fin n, if rankMask n h K i then h i else 0 := by
    simpa only [List.map_id'] using selectedSteps_sum_map (fun x : ℝ => x) n h (rankMask n h K)
  rw [hs,← Equiv.sum_comp (rankOrder n h) (fun i => if rankMask n h K i then h i else 0)]
  simp only [rankMask,Equiv.symm_apply_apply,decide_eq_true_eq]
  have hf : (fun i : Fin n => if i.val<K then h (rankOrder n h i) else 0)=
      (fun i => if i.val<K then rankAt n (rankedValue n h) i.val else 0) := by
    funext i
    by_cases hi : i.val<K
    · have hv := hbig i hi
      have hpos : 0 ≤ h (rankOrder n h i) := by
        unfold rankedValue at hv
        rcases lt_max_iff.mp hv with hpos | hzero
        · linarith
        · linarith
      simp [hi,rankAt,i.isLt,rankedValue,max_eq_left hpos]
    · simp [hi]
  rw [hf,sum_fin_prefix n K hK]

end
end SilverAudit.Bands
