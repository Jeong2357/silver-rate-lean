-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CartesianBadBudgets

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 2400000

theorem weighted_abs_gain_identity {α : Type*} (S : Finset α) (w g : α → ℝ) :
    (∑ v ∈ S,w v*|g v|)=2*(∑ v ∈ S,w v*max (g v) 0)-(∑ v ∈ S,w v*g v) := by
  have hterm : ∀ v : α,w v*|g v|=2*(w v*max (g v) 0)-w v*g v := by
    intro v
    by_cases hv : 0 ≤ g v
    · rw [abs_of_nonneg hv,max_eq_left hv]
      ring
    · rw [abs_of_neg (lt_of_not_ge hv),max_eq_right (le_of_not_ge hv)]
      ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib,Finset.mul_sum]

theorem absolute_gain_from_partition {α : Type*} [DecidableEq α] (S good : Finset α) (w g : α → ℝ) (P R D : ℝ)
    (hsub : good ⊆ S) (hw : ∀ v ∈ S,0 ≤ w v)
    (hgood : (∑ v ∈ good,w v*max (g v) 0) ≤ P)
    (hrest : (∑ v ∈ S\good,w v*|g v|) ≤ R)
    (hsigned : |∑ v ∈ S,w v*g v| ≤ D) :
    (∑ v ∈ S,w v*|g v|) ≤ 2*(P+R)+D := by
  classical
  have hrestPos : (∑ v ∈ S\good,w v*max (g v) 0) ≤ R := by
    calc
      _ ≤ ∑ v ∈ S\good,w v*|g v| := Finset.sum_le_sum (fun v hv =>
        mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (hw v (Finset.mem_sdiff.mp hv).1))
      _ ≤ R := hrest
  have hdis : Disjoint good (S\good) := Finset.disjoint_left.mpr (fun v hv hv' => (Finset.mem_sdiff.mp hv').2 hv)
  have hsplit : (∑ v ∈ S,w v*max (g v) 0)=
      (∑ v ∈ good,w v*max (g v) 0)+(∑ v ∈ S\good,w v*max (g v) 0) := by
    rw [← Finset.sum_union hdis,Finset.union_sdiff_of_subset hsub]
  rw [weighted_abs_gain_identity,hsplit]
  have hlow := (abs_le.mp hsigned).1
  linarith

theorem absolute_gain_from_excess {α : Type*} (S : Finset α) (w g E : α → ℝ) (C W A : ℝ)
    (hC : 0 ≤ C) (hgain : ∀ v ∈ S,w v*|g v| ≤ C*(w v+E v))
    (hweight : (∑ v ∈ S,w v) ≤ W) (hexcess : (∑ v ∈ S,E v) ≤ A) :
    (∑ v ∈ S,w v*|g v|) ≤ C*(W+A) := by
  have hh := Finset.sum_le_sum hgain
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add hweight hexcess) hC)

end
end SilverAudit.Bands
