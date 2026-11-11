-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RankPaddedFloor

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 1800000

theorem rankPaddedWeight_mono (n i j : ℕ) (h : Fin n → ℝ) (B : ℝ) (hij : i ≤ j) (hj : j<n)
    (hB : B ≤ rankedValue n h ⟨j,hj⟩) : rankPaddedWeight n h j B ≤ rankPaddedWeight n h i B := by
  have hi : i<n := hij.trans_lt hj
  unfold rankPaddedWeight
  rw [rankAt,rankAt,dif_pos hj,dif_pos hi]
  have hm := rankedValue_antitone n h (show (⟨i,hi⟩ : Fin n) ≤ ⟨j,hj⟩ from hij)
  exact Real.rpow_le_rpow (sub_nonneg.mpr hB) (by linarith) Silver.nu_positive.le

/-- The Abel budget is now instantiated for actual ranked cuts, actual signed
prefix-max masses, and the actual mixed lower bound. -/
theorem actual_rank_abel_budget (n a m : ℕ) (h : Fin n → ℝ) (B Λ δ : ℝ)
    (ham : a+m<n) (hB : 2 ≤ B) (hΛ : 2 ≤ Λ) (hδ : 0 ≤ δ)
    (hlast : B < rankedValue n h ⟨a+m,ham⟩)
    (hφ : ∀ s : ℝ, 0 ≤ s → ArcCost.phi s ≤ (1+δ)*(s+B))
    (herror : Problem.worstCase (List.ofFn h) ≤ ENNReal.ofReal (1/(2*Λ))) :
    rankPaddedPotential n h a B Λ-
      Silver.coefficient*rankPaddedWeight n h a B*(rankPaddedLog n h a B Λ-Real.log Λ)+
      (∑ j ∈ Finset.range (m+1),rankPaddedExcess n h (a+j) B Λ) ≤
    rankPaddedPotential n h (a+m+1) B Λ+
      Silver.coefficient*δ*(((a : ℝ)+2)*rankPaddedWeight n h a B+
        (∑ j ∈ Finset.range m,rankPaddedWeight n h (a+j+1) B)) := by
  let P : ℕ → ℝ := fun j => rankPaddedPotential n h (a+j) B Λ
  let L : ℕ → ℝ := fun j => rankPaddedLog n h (a+j) B Λ-Real.log Λ
  let w : ℕ → ℝ := fun j => rankPaddedWeight n h (a+j) B
  let E : ℕ → ℝ := fun j => rankPaddedExcess n h (a+j) B Λ
  have hw : 0 ≤ w m := by
    change 0 ≤ (rankAt n (rankedValue n h) (a+m)-B)^Silver.nu
    rw [rankAt,dif_pos ham]
    exact Real.rpow_nonneg (sub_nonneg.mpr hlast.le) _
  have hdec : ∀ j < m, w (j+1) ≤ w j := by
    intro j hj
    have hja : a+j+1 ≤ a+m := by omega
    have hjn : a+j+1<n := hja.trans_lt ham
    have hm := rankedValue_antitone n h (show (⟨a+j+1,hjn⟩ : Fin n) ≤ ⟨a+m,ham⟩ from hja)
    have hBj : B ≤ rankedValue n h ⟨a+j+1,hjn⟩ := hlast.le.trans hm
    exact rankPaddedWeight_mono n (a+j) (a+j+1) h B (by omega) hjn hBj
  have hL : ∀ j : ℕ, 1 ≤ j → j ≤ m+1 → -δ*((j : ℝ)+((a : ℝ)+1)) ≤ L j := by
    intro j hj hjm
    have hK : a+j ≤ n := by omega
    have hbig : ∀ i : Fin n, i.val<a+j → B < rankedValue n h i := by
      intro i hi
      have him : i.val ≤ a+m := by omega
      exact hlast.trans_le (rankedValue_antitone n h (show i ≤ ⟨a+m,ham⟩ from him))
    have hf := rank_padded_log_floor n (a+j) h B Λ δ hK hB hΛ hδ hbig hφ herror
    dsimp only [L]
    push_cast at hf
    convert hf using 1 <;> ring
  have hstep : ∀ j < m+1, P j-P (j+1)=Silver.coefficient*w j*(L j-L (j+1))-E j := by
    intro j hj
    dsimp only [P,L,w,E]
    have hh := rankPadded_energy_recurrence n (a+j) h B Λ
    unfold rankPaddedGain at hh
    simpa only [Nat.add_assoc,sub_sub_sub_cancel_right] using hh
  have hb := rank_energy_abel_bound P L w E Silver.coefficient δ ((a : ℝ)+1) m
    Silver.coefficient_positive.le hw hdec hL hstep
  dsimp only [P,L,w,E] at hb
  simpa only [Nat.add_zero,Nat.add_assoc,show (1 : ℝ)+((a : ℝ)+1)=(a : ℝ)+2 by ring] using hb

end
end SilverAudit.Bands
