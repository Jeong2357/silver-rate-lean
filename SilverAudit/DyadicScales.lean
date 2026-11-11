-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.AbsoluteGainLemma

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 2600000

def dyadicScale (U : ℝ) (i : ℕ) : ℝ := U/(2:ℝ)^i

theorem dyadicScale_positive (U : ℝ) (hU : 0 < U) (i : ℕ) : 0 < dyadicScale U i := div_pos hU (by positivity)

theorem dyadicScale_succ (U : ℝ) (i : ℕ) : dyadicScale U (i+1)=dyadicScale U i/2 := by
  unfold dyadicScale
  rw [pow_succ]
  ring

theorem dyadicScale_antitone (U : ℝ) (hU : 0 ≤ U) : Antitone (dyadicScale U) := by
  apply antitone_nat_of_succ_le
  intro i
  rw [dyadicScale_succ]
  have hp : 0 ≤ dyadicScale U i := div_nonneg hU (by positivity)
  linarith

theorem dyadicScale_strictAnti (U : ℝ) (hU : 0 < U) : StrictAnti (dyadicScale U) := by
  apply strictAnti_nat_of_succ_lt
  intro i
  rw [dyadicScale_succ]
  have hp := dyadicScale_positive U hU i
  linarith

theorem dyadicScale_stop_exists (U Y : ℝ) (hY : 0 < Y) : ∃ m : ℕ,dyadicScale U m<2*Y := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (U/(2*Y)) (by norm_num : (1:ℝ)<2)
  refine ⟨m,?_⟩
  unfold dyadicScale
  apply (div_lt_iff₀ (by positivity : (0:ℝ)<2^m)).mpr
  have hh := (div_lt_iff₀ (by positivity : 0 < 2*Y)).mp hm
  nlinarith

def dyadicStop (U Y : ℝ) (hY : 0 < Y) : ℕ := Nat.find (dyadicScale_stop_exists U Y hY)

theorem dyadicStop_small (U Y : ℝ) (hY : 0 < Y) : dyadicScale U (dyadicStop U Y hY)<2*Y :=
  Nat.find_spec (dyadicScale_stop_exists U Y hY)

theorem dyadicStop_positive (U Y : ℝ) (hY : 0 < Y) (hUY : 2*Y ≤ U) : 1 ≤ dyadicStop U Y hY := by
  have hh := dyadicStop_small U Y hY
  by_contra hn
  have hz : dyadicStop U Y hY=0 := by omega
  rw [hz] at hh
  simp only [dyadicScale,pow_zero,div_one] at hh
  linarith

theorem dyadicStop_large (U Y : ℝ) (hY : 0 < Y) (hUY : 2*Y ≤ U) :
    Y ≤ dyadicScale U (dyadicStop U Y hY) := by
  have hm := dyadicStop_positive U Y hY hUY
  have hmin := Nat.find_min (dyadicScale_stop_exists U Y hY)
    (show dyadicStop U Y hY-1<dyadicStop U Y hY from by omega)
  have hprev : 2*Y ≤ dyadicScale U (dyadicStop U Y hY-1) := le_of_not_gt hmin
  have hidx : dyadicStop U Y hY-1+1=dyadicStop U Y hY := by omega
  rw [← hidx,dyadicScale_succ]
  linarith

/-- The exact finite dyadic band family used by the source multiband budget. -/
theorem dyadic_band_scales (U Y : ℝ) (hY : 0 < Y) (hUY : 2*Y ≤ U) :
    ∃ m : ℕ,1 ≤ m ∧ Y ≤ dyadicScale U m ∧ dyadicScale U m<2*Y ∧
      (∀ i : ℕ,i ≤ m → Y ≤ dyadicScale U i) ∧
      (∀ i j : ℕ,i<j → dyadicScale U j<dyadicScale U i) := by
  have hU : 0 < U := lt_of_lt_of_le (by positivity : 0 < 2*Y) hUY
  let m := dyadicStop U Y hY
  have hm := dyadicStop_large U Y hY hUY
  exact ⟨m,dyadicStop_positive U Y hY hUY,hm,dyadicStop_small U Y hY,
    fun i hi => hm.trans (dyadicScale_antitone U hU.le hi),fun i j hij => dyadicScale_strictAnti U hU hij⟩

end
end SilverAudit.Bands
