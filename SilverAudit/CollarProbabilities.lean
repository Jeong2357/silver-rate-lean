-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.NeighborhoodLemma
import Mathlib.Analysis.SpecialFunctions.Sigmoid

namespace SilverAudit.Transport
noncomputable section
set_option maxHeartbeats 7500000

def collarCDF (J : ℕ) (F : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j=0 then 0 else if j ≤ J then F (j-1) else 1

def collarProbability (J : ℕ) (F : ℕ → ℝ) (j : ℕ) : ℝ :=
  collarCDF J F (j+1)-collarCDF J F j

theorem collarCDF_zero (J : ℕ) (F : ℕ → ℝ) : collarCDF J F 0=0 := by simp [collarCDF]

theorem collarCDF_top (J : ℕ) (F : ℕ → ℝ) : collarCDF J F (J+1)=1 := by simp [collarCDF]

theorem collarCDF_bounds (J : ℕ) (F : ℕ → ℝ) (hF : ∀ j,0 ≤ F j ∧ F j ≤ 1) (j : ℕ) :
    0 ≤ collarCDF J F j ∧ collarCDF J F j ≤ 1 := by
  unfold collarCDF
  split_ifs <;> first | exact ⟨le_rfl,zero_le_one⟩ | exact hF _ | exact ⟨zero_le_one,le_rfl⟩

theorem collarCDF_monotone (J : ℕ) (F : ℕ → ℝ) (hF : ∀ j,0 ≤ F j ∧ F j ≤ 1) (hmono : Monotone F) :
    Monotone (collarCDF J F) := by
  apply monotone_nat_of_le_succ
  intro j
  by_cases hj0 : j=0
  · subst j
    rw [collarCDF_zero]
    exact (collarCDF_bounds J F hF 1).1
  · by_cases hjJ : j+1 ≤ J
    · simp only [collarCDF,hj0,Nat.add_one_ne_zero,if_false,if_pos hjJ,if_pos (by omega : j ≤ J),Nat.add_sub_cancel]
      exact hmono (by omega)
    · by_cases hj : j ≤ J
      · simp only [collarCDF,hj0,Nat.add_one_ne_zero,if_false,if_pos hj,if_neg hjJ]
        exact (hF _).2
      · simp only [collarCDF,hj0,Nat.add_one_ne_zero,if_false,if_neg hj,if_neg hjJ,le_refl]

theorem collarProbability_nonneg (J : ℕ) (F : ℕ → ℝ) (hF : ∀ j,0 ≤ F j ∧ F j ≤ 1) (hmono : Monotone F)
    (j : ℕ) : 0 ≤ collarProbability J F j := sub_nonneg.mpr (collarCDF_monotone J F hF hmono (Nat.le_succ _))

theorem collarProbability_prefix (J : ℕ) (F : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n,collarProbability J F j)=collarCDF J F n := by
  unfold collarProbability
  rw [Finset.sum_range_sub,collarCDF_zero,sub_zero]

theorem collarProbability_sum (J : ℕ) (F : ℕ → ℝ) :
    (∑ j ∈ Finset.range (J+1),collarProbability J F j)=1 := by
  rw [collarProbability_prefix,collarCDF_top]

theorem collarProbability_first (J : ℕ) (F : ℕ → ℝ) (hJ : 1 ≤ J) : collarProbability J F 0=F 0 := by
  simp [collarProbability,collarCDF,hJ]

theorem collarProbability_last (J : ℕ) (F : ℕ → ℝ) (hJ : 1 ≤ J) :
    collarProbability J F J=1-F (J-1) := by
  simp [collarProbability,collarCDF,show J ≠ 0 by omega]

theorem collarProbability_interior (J : ℕ) (F : ℕ → ℝ) (i : ℕ) (hi0 : 0 < i) (hiJ : i < J) :
    collarProbability J F i=F i-F (i-1) := by
  simp [collarProbability,collarCDF,show i ≠ 0 by omega,show i+1 ≤ J by omega,hiJ.le]

theorem collarProbability_tail (J : ℕ) (F : ℕ → ℝ) (i : ℕ) (hi : i ≤ J) :
    (∑ j ∈ Finset.range (J+1),if i<j then collarProbability J F j else 0)=1-collarCDF J F (i+1) := by
  classical
  have hfilter : (Finset.range (J+1)).filter (fun j => j ≤ i)=Finset.range (i+1) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  have hprefix : (∑ j ∈ Finset.range (J+1),if j ≤ i then collarProbability J F j else 0)=collarCDF J F (i+1) := by
    rw [← Finset.sum_filter,hfilter,collarProbability_prefix]
  have hsplit : (∑ j ∈ Finset.range (J+1),if j ≤ i then collarProbability J F j else 0)+
      (∑ j ∈ Finset.range (J+1),if i<j then collarProbability J F j else 0)=1 := by
    rw [← Finset.sum_add_distrib,← collarProbability_sum J F]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : j ≤ i
    · simp only [h,not_lt.mpr h,if_true,if_false,add_zero]
    · simp only [h,lt_of_not_ge h,if_true,if_false,zero_add]
  linarith only [hprefix,hsplit]

end
end SilverAudit.Transport
