-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.EffectiveRankWindow
import SilverAudit.IntegratedJumpBudget

namespace SilverAudit.Bands
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2200000

/-- Except at the finitely many step thresholds, the actual threshold cut is
exactly the finite jump function used in the integral calculation. -/
theorem effectiveRankLog_jump_ae (n a m : ℕ) (h : Fin n → ℝ) (B Λ L H : ℝ)
    (ham : a+m<n)
    (hinterval : effectiveRankWindow n h B L H=
      Finset.univ.filter (fun i : Fin n => a ≤ i.val ∧ i.val ≤ a+m)) :
    ∀ᵐ y ∂volume,y ∈ Icc L H →
      effectiveRankLog n h B Λ y-Real.log Λ=
        jumpLog (fun j => rankPaddedGain n h (a+j) B Λ)
          (fun j => Real.log (rankAt n (rankedValue n h) (a+j)-B)) (m+1)
          (effectiveRankLog n h B Λ H-Real.log Λ) y := by
  classical
  let t : ℕ → ℝ := fun j => Real.log (rankAt n (rankedValue n h) (a+j)-B)
  have hne : ∀ᵐ y ∂volume,∀ j : Fin (m+1),y ≠ t j.val := by
    rw [ae_all_iff]
    intro j
    exact volume.ae_ne (t j.val)
  filter_upwards [hne] with y hy
  intro hymem
  have hid := effectiveRankLog_window n h B Λ L H y hymem
  rw [hinterval] at hid
  have hsum :
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => a ≤ i.val ∧ i.val ≤ a+m),
        if y < Real.log (rankedValue n h i-B) then rankPaddedGain n h i.val B Λ else 0)=
      ∑ j ∈ Finset.range (m+1),if y < t j then rankPaddedGain n h (a+j) B Λ else 0 := by
    calc
      _ = ∑ i ∈ Finset.univ.filter (fun i : Fin n => a ≤ i.val ∧ i.val ≤ a+m),
          if y < Real.log (rankAt n (rankedValue n h) i.val-B) then rankPaddedGain n h i.val B Λ else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [rankAt,dif_pos i.isLt]
      _ = _ := sum_rank_interval n a m ham (fun j =>
        if y < Real.log (rankAt n (rankedValue n h) j-B) then rankPaddedGain n h j B Λ else 0)
  rw [hsum] at hid
  have hind : (∑ j ∈ Finset.range (m+1),if y < t j then rankPaddedGain n h (a+j) B Λ else 0)=
      ∑ j ∈ Finset.range (m+1),(Iic (t j)).indicator (fun _ => rankPaddedGain n h (a+j) B Λ) y := by
    apply Finset.sum_congr rfl
    intro j hj
    have hneq := hy ⟨j,Finset.mem_range.mp hj⟩
    by_cases hlt : y<t j
    · simp [hlt,hlt.le]
    · have hnot : ¬ y ≤ t j := by
        intro hh
        exact hneq (le_antisymm hh (le_of_not_gt hlt))
      simp [hlt,hnot]
  rw [hind] at hid
  dsimp only [jumpLog]
  change effectiveRankLog n h B Λ y-Real.log Λ=
    effectiveRankLog n h B Λ H-Real.log Λ-
      ∑ j ∈ Finset.range (m+1),(Iic (t j)).indicator (fun _ => rankPaddedGain n h (a+j) B Λ) y
  linarith

end
end SilverAudit.Bands
