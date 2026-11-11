-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RankHarmonicBudget

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 1800000

theorem rankPaddedWeight_envelope (n K : ℕ) (h : Fin n → ℝ) (B W : ℝ) (hK : K<n)
    (hB : 0 ≤ B) (hstep : B ≤ rankedValue n h ⟨K,hK⟩)
    (henv : ((K : ℝ)+1)*(rankedValue n h ⟨K,hK⟩)^Silver.nu ≤ W) :
    ((K : ℝ)+1)*rankPaddedWeight n h K B ≤ W := by
  unfold rankPaddedWeight
  rw [rankAt,dif_pos hK]
  have hp := Real.rpow_le_rpow (sub_nonneg.mpr hstep) (show rankedValue n h ⟨K,hK⟩-B ≤ rankedValue n h ⟨K,hK⟩ by linarith) Silver.nu_positive.le
  have hh := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (K : ℝ)+1)
  exact hh.trans henv

/-- The exact Abel drift of any actual ranked interval is controlled by its
weak rank envelope and the logarithm of its rank ratio. -/
theorem actual_rank_drift_bound (n a m : ℕ) (h : Fin n → ℝ) (B W : ℝ)
    (ham : a+m<n) (hB : 0 ≤ B) (hW : 0 ≤ W)
    (hsteps : B ≤ rankedValue n h ⟨a+m,ham⟩)
    (henv : ∀ i : Fin n, a ≤ i.val → ((i.val : ℝ)+1)*(rankedValue n h i)^Silver.nu ≤ W) :
    ((a : ℝ)+2)*rankPaddedWeight n h a B+(∑ j ∈ Finset.range m,rankPaddedWeight n h (a+j+1) B) ≤
      W*(2+Real.log (((a+m+1 : ℕ) : ℝ)/((a+1 : ℕ) : ℝ))) := by
  let w := fun i => rankPaddedWeight n h i B
  have ha : a<n := by omega
  have hfirstStep : B ≤ rankedValue n h ⟨a,ha⟩ := hsteps.trans (rankedValue_antitone n h (show (⟨a,ha⟩ : Fin n) ≤ ⟨a+m,ham⟩ from by change a ≤ a+m; omega))
  have hfirst := rankPaddedWeight_envelope n a h B W ha hB hfirstStep (henv ⟨a,ha⟩ le_rfl)
  have hfirst0 : 0 ≤ w a := by
    dsimp only [w,rankPaddedWeight]
    rw [rankAt,dif_pos ha]
    exact Real.rpow_nonneg (sub_nonneg.mpr hfirstStep) _
  have hhead : ((a : ℝ)+2)*w a ≤ 2*W := by
    have ha0 : 0 ≤ (a : ℝ) := Nat.cast_nonneg a
    nlinarith [mul_nonneg ha0 hfirst0]
  have henv' : ∀ j ∈ Finset.Ico (a+1) (a+m+1), ((j : ℝ)+1)*w j ≤ W := by
    intro j hj
    have hjn : j<n := by have hh := Finset.mem_Ico.mp hj; omega
    have hjm : j ≤ a+m := by have hh := Finset.mem_Ico.mp hj; omega
    have hBj : B ≤ rankedValue n h ⟨j,hjn⟩ := hsteps.trans (rankedValue_antitone n h (show (⟨j,hjn⟩ : Fin n) ≤ ⟨a+m,ham⟩ from hjm))
    exact rankPaddedWeight_envelope n j h B W hjn hB hBj (henv ⟨j,hjn⟩ (by change a ≤ j; have := (Finset.mem_Ico.mp hj).1; omega))
  have hs := rank_weight_harmonic_bound (a+1) (a+m+1) W w (by omega) (by omega) hW henv'
  rw [Finset.sum_Ico_eq_sum_range] at hs
  have hd : a+m+1-(a+1)=m := by omega
  rw [hd] at hs
  have hf : (fun j => w (a+1+j))=(fun j => w (a+j+1)) := by funext j; congr 1; omega
  rw [hf] at hs
  dsimp only [w] at hs hhead
  nlinarith

end
end SilverAudit.Bands
