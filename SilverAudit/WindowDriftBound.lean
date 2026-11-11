-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.WindowStateBounds

namespace SilverAudit.Bands
open Capacity SignedIntervals Set
noncomputable section
set_option maxHeartbeats 2200000

/-- The total weight and the exact Abel drift of any actual consecutive
logarithmic window are bounded uniformly by its length. -/
theorem actual_window_drift (n r a m : ℕ) (h : Fin n → ℝ) (B L H W M u : ℝ)
    (ham : a+m<n) (hra : r<a) (hB : 0 ≤ B) (hW : 0 ≤ W) (hM : 0 ≤ M) (hu : 1 ≤ u)
    (hLH : L ≤ H) (hwidth : H-L ≤ M*u)
    (henv : ∀ i : Fin n,r ≤ i.val → ((i.val : ℝ)+1)*(rankedValue n h i)^Silver.nu ≤ W)
    (hband : ∀ i : Fin n,a ≤ i.val → i.val ≤ a+m → B < rankedValue n h i ∧ Real.log (rankedValue n h i-B) ∈ Icc L H) :
    (∑ j ∈ Finset.range (m+1),rankPaddedWeight n h (a+j) B) ≤ Real.exp Silver.nu*(M+1)*W*u ∧
    ((a : ℝ)+2)*rankPaddedWeight n h a B+
      (∑ j ∈ Finset.range m,rankPaddedWeight n h (a+j+1) B) ≤
        2*W+Real.exp Silver.nu*(M+1)*W*u := by
  let S := Finset.univ.filter (fun i : Fin n => a ≤ i.val ∧ i.val ≤ a+m)
  have hs := actual_rank_window_weights n r h B L H W S hB hLH hW
    (fun i hi => by have hh := (Finset.mem_filter.mp hi).2.1; omega)
    (fun i hi => (hband i (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2).1)
    (fun i hi => (hband i (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2).2) henv
  have hsum : (∑ i ∈ S,rankPaddedWeight n h i.val B)=
      ∑ j ∈ Finset.range (m+1),rankPaddedWeight n h (a+j) B := sum_rank_interval n a m ham (fun j => rankPaddedWeight n h j B)
  rw [hsum] at hs
  have hwidth' : H-L+1 ≤ (M+1)*u := by nlinarith
  have hm := mul_le_mul_of_nonneg_left hwidth' (mul_nonneg (Real.exp_nonneg Silver.nu) hW)
  have hsumBound : (∑ j ∈ Finset.range (m+1),rankPaddedWeight n h (a+j) B) ≤ Real.exp Silver.nu*(M+1)*W*u := by nlinarith
  have ha : a<n := by omega
  have hfirstStep := (hband ⟨a,ha⟩ (by rfl) (by change a ≤ a+m; omega)).1
  have hfirst := rankPaddedWeight_envelope n a h B W ha hB hfirstStep.le (henv ⟨a,ha⟩ (by change r ≤ a; omega))
  have hw : 0 ≤ rankPaddedWeight n h a B := by
    unfold rankPaddedWeight
    rw [rankAt,dif_pos ha]
    exact Real.rpow_nonneg (sub_nonneg.mpr hfirstStep.le) _
  have hhead : ((a : ℝ)+2)*rankPaddedWeight n h a B ≤ 2*W := by
    nlinarith [mul_nonneg (Nat.cast_nonneg a) hw]
  have hsplit : (∑ j ∈ Finset.range (m+1),rankPaddedWeight n h (a+j) B)=
      rankPaddedWeight n h a B+(∑ j ∈ Finset.range m,rankPaddedWeight n h (a+j+1) B) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.add_zero,Nat.add_assoc,add_comm]
  constructor
  · exact hsumBound
  · rw [hsplit] at hsumBound
    nlinarith

end
end SilverAudit.Bands
