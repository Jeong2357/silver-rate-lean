-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.SplitWindowBudget

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 2000000

/-- The complete consecutive-window excess and absolute gain bounds for
actual ranked cuts, supplied only with their already established pointwise
floors, endpoint bounds, and weight drift. -/
theorem actual_rank_window_gain_budget (n a m : ℕ) (h : Fin n → ℝ) (B Λ d A D PW : ℝ)
    (ham : a+m<n) (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hd : 0 ≤ d)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hPW : 0 ≤ PW)
    (hlast : B < rankedValue n h ⟨a+m,ham⟩)
    (hfloor : ∀ j : ℕ,1 ≤ j → j ≤ m+1 →
      -d*((a+j : ℕ)+1 : ℕ) ≤ rankPaddedLog n h (a+j) B Λ-Real.log Λ)
    (hfirst : rankPaddedWeight n h a B*(rankPaddedLog n h a B Λ-Real.log Λ) ≤ A)
    (hdrift : ((a : ℝ)+2)*rankPaddedWeight n h a B+
      (∑ j ∈ Finset.range m,rankPaddedWeight n h (a+j+1) B) ≤ D)
    (hPend : rankPaddedPotential n h (a+m+1) B Λ ≤ PW) :
    (∑ j ∈ Finset.range (m+1),rankPaddedExcess n h (a+j) B Λ) ≤ Silver.coefficient*(A+d*D)+PW ∧
    |∑ j ∈ Finset.range (m+1),rankPaddedWeight n h (a+j) B*rankPaddedGain n h (a+j) B Λ| ≤
      A+d*D+PW/Silver.coefficient := by
  let P := fun j => rankPaddedPotential n h (a+j) B Λ
  let L := fun j => rankPaddedLog n h (a+j) B Λ-Real.log Λ
  let w := fun j => rankPaddedWeight n h (a+j) B
  let E := fun j => rankPaddedExcess n h (a+j) B Λ
  have hw : 0 ≤ w m := by
    change 0 ≤ (rankAt n (rankedValue n h) (a+m)-B)^Silver.nu
    rw [rankAt,dif_pos ham]
    exact Real.rpow_nonneg (sub_nonneg.mpr hlast.le) _
  have hdec : ∀ j < m,w (j+1) ≤ w j := by
    intro j hj
    have hja : a+j+1 ≤ a+m := by omega
    have hjn : a+j+1<n := hja.trans_lt ham
    have hm := rankedValue_antitone n h (show (⟨a+j+1,hjn⟩ : Fin n) ≤ ⟨a+m,ham⟩ from hja)
    exact rankPaddedWeight_mono n (a+j) (a+j+1) h B (by omega) hjn (hlast.le.trans hm)
  have hL : ∀ j : ℕ,1 ≤ j → j ≤ m+1 → -d*((j : ℝ)+((a : ℝ)+1)) ≤ L j := by
    intro j hj hjm
    have hh := hfloor j hj hjm
    dsimp only [L]
    push_cast at hh
    convert hh using 1 <;> ring
  have hstep : ∀ j < m+1,P j-P (j+1)=Silver.coefficient*w j*(L j-L (j+1))-E j := by
    intro j hj
    dsimp only [P,L,w,E]
    have hh := rankPadded_energy_recurrence n (a+j) h B Λ
    unfold rankPaddedGain at hh
    simpa only [Nat.add_assoc,sub_sub_sub_cancel_right] using hh
  have hE : ∀ j < m+1,0 ≤ E j := by
    intro j hj
    have hjm : a+j ≤ a+m := by omega
    have hjn : a+j<n := hjm.trans_lt ham
    exact rankPaddedExcess_nonnegative n (a+j) h B Λ hjn hB hΛ
      (hlast.trans_le (rankedValue_antitone n h (show (⟨a+j,hjn⟩ : Fin n) ≤ ⟨a+m,ham⟩ from hjm)))
  have hP0 : 0 ≤ P 0 := by
    change 0 ≤ massPotential (cutMasses n h (rankMask n h (a+0)) B Λ)
    unfold massPotential
    apply List.sum_nonneg
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact Real.rpow_nonneg (cutMasses_positive n h _ B Λ (by linarith) hΛ y hy).le _
  have hfirst' : w 0*L 0 ≤ A := by simpa only [w,L,Nat.add_zero] using hfirst
  have hdrift' : (1+((a : ℝ)+1))*w 0+(∑ j ∈ Finset.range m,w (j+1)) ≤ D := by
    simpa only [w,Nat.add_zero,Nat.add_assoc,show (1 : ℝ)+((a : ℝ)+1)=(a : ℝ)+2 by ring] using hdrift
  have hPend' : P (m+1) ≤ PW := by simpa only [P,Nat.add_assoc] using hPend
  have hb := split_window_budget P L w E m Silver.coefficient d ((a : ℝ)+1) A D PW
    Silver.coefficient_positive hd hA hD hPW hw hdec hL hfirst' hdrift' hstep hE hP0 hPend'
  have hG : (∑ j ∈ Finset.range (m+1),w j*(L j-L (j+1)))=
      ∑ j ∈ Finset.range (m+1),rankPaddedWeight n h (a+j) B*rankPaddedGain n h (a+j) B Λ := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [w,L,rankPaddedGain,Nat.add_assoc,sub_sub_sub_cancel_right]
  rw [hG] at hb
  exact hb

end
end SilverAudit.Bands
