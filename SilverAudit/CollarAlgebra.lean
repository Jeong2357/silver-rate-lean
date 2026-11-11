-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TileBudgetLemma
import SilverAudit.PruningLemma

namespace SilverAudit.Transport
noncomputable section
set_option maxHeartbeats 7500000

def collarSet (V : Finset (List Bool)) (distance : List Bool → ℝ) (threshold : ℝ) : Finset (List Bool) :=
  V.filter (fun v => distance v ≤ threshold)

def collarMask (J : ℕ) (p τ : ℕ → ℝ) (distance : List Bool → ℝ) (v : List Bool) : ℝ :=
  ∑ j ∈ Finset.range (J+1),if τ j<distance v then p j else 0

theorem collarMask_nonneg (J : ℕ) (p τ : ℕ → ℝ) (distance : List Bool → ℝ)
    (hp : ∀ j ∈ Finset.range (J+1),0 ≤ p j) (v : List Bool) : 0 ≤ collarMask J p τ distance v := by
  apply Finset.sum_nonneg
  intro j hj
  split_ifs <;> first | exact hp j hj | exact le_rfl

theorem collarMask_le_one (J : ℕ) (p τ : ℕ → ℝ) (distance : List Bool → ℝ)
    (hp : ∀ j ∈ Finset.range (J+1),0 ≤ p j) (hsum : (∑ j ∈ Finset.range (J+1),p j)=1)
    (v : List Bool) : collarMask J p τ distance v ≤ 1 := by
  rw [← hsum]
  apply Finset.sum_le_sum
  intro j hj
  split_ifs <;> first | exact le_rfl | exact hp j hj

theorem one_sub_collarMask (J : ℕ) (p τ : ℕ → ℝ) (distance : List Bool → ℝ)
    (hsum : (∑ j ∈ Finset.range (J+1),p j)=1) (v : List Bool) :
    1-collarMask J p τ distance v=
      ∑ j ∈ Finset.range (J+1),if distance v ≤ τ j then p j else 0 := by
  rw [← hsum,collarMask,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : distance v ≤ τ j
  · simp only [h,not_lt.mpr h,if_true,if_false,sub_zero]
  · simp only [h,lt_of_not_ge h,if_true,if_false,sub_self]

/-- Exact finite layer-cake identity for the source mask, including thresholds
at which the distance equals a collar radius. -/
theorem collar_layer_sum (V : Finset (List Bool)) (J : ℕ) (p τ : ℕ → ℝ)
    (distance f : List Bool → ℝ) (hsum : (∑ j ∈ Finset.range (J+1),p j)=1) :
    (∑ v ∈ V,(1-collarMask J p τ distance v)*f v)=
      ∑ j ∈ Finset.range (J+1),p j*(∑ v ∈ collarSet V distance (τ j),f v) := by
  classical
  simp_rw [one_sub_collarMask J p τ distance hsum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [collarSet,Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  by_cases h : distance v ≤ τ j <;> simp [h]

theorem collar_triangular_sum (J : ℕ) (p B : ℕ → ℝ) :
    (∑ j ∈ Finset.range (J+1),p j*(∑ i ∈ Finset.range (J+1),if i<j then B i else 0))=
      ∑ i ∈ Finset.range (J+1),B i*(∑ j ∈ Finset.range (J+1),if i<j then p j else 0) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : i<j <;> simp [h,mul_comm]

/-- Weighted collar cancellation. The negative interior coefficients absorb
all interior boundary budgets; only the small endpoint coefficients survive. -/
theorem weighted_collar_bound (V : Finset (List Bool)) (J : ℕ) (p τ B : ℕ → ℝ)
    (distance f : List Bool → ℝ) (γ E rem : ℝ)
    (hp : ∀ j ∈ Finset.range (J+1),0 ≤ p j)
    (hsum : (∑ j ∈ Finset.range (J+1),p j)=1)
    (hB : ∀ j ∈ Finset.range (J+1),0 ≤ B j)
    (hcollar : ∀ j ∈ Finset.range (J+1),(∑ v ∈ collarSet V distance (τ j),f v) ≤
      B j-γ*(∑ i ∈ Finset.range (J+1),if i<j then B i else 0)+E)
    (hcoeff : ∀ i ∈ Finset.range (J+1),p i-γ*(∑ j ∈ Finset.range (J+1),if i<j then p j else 0) ≤ rem) :
    (∑ v ∈ V,(1-collarMask J p τ distance v)*f v) ≤ rem*(∑ i ∈ Finset.range (J+1),B i)+E := by
  rw [collar_layer_sum V J p τ distance f hsum]
  have hs := Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hcollar j hj) (hp j hj))
  have hid : (∑ j ∈ Finset.range (J+1),p j*(B j-γ*(∑ i ∈ Finset.range (J+1),if i<j then B i else 0)+E))=
      (∑ i ∈ Finset.range (J+1),(p i-γ*(∑ j ∈ Finset.range (J+1),if i<j then p j else 0))*B i)+E := by
    have hsplit (j : ℕ) : p j*(B j-γ*(∑ i ∈ Finset.range (J+1),if i<j then B i else 0)+E)=
        p j*B j-γ*(p j*(∑ i ∈ Finset.range (J+1),if i<j then B i else 0))+p j*E := by ring
    simp_rw [hsplit,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    rw [← Finset.mul_sum,collar_triangular_sum,← Finset.sum_mul,hsum,one_mul]
    simp_rw [sub_mul,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 2
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hid] at hs
  have hc := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hcoeff i hi) (hB i hi))
  rw [← Finset.mul_sum] at hc
  linarith only [hs,hc]

end
end SilverAudit.Transport
