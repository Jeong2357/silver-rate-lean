-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CutStateAccounting

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 1800000

theorem rankMask_succ_update (n K : ℕ) (h : Fin n → ℝ) (hK : K<n) :
    rankMask n h (K+1)=Function.update (rankMask n h K) (rankOrder n h ⟨K,hK⟩) true := by
  funext i
  by_cases hi : i=rankOrder n h ⟨K,hK⟩
  · subst i
    simp [rankMask]
  · have hr : ((rankOrder n h).symm i).val ≠ K := by
      intro he
      have hf : (rankOrder n h).symm i=⟨K,hK⟩ := Fin.ext he
      have heq := congrArg (rankOrder n h) hf
      simp only [Equiv.apply_symm_apply] at heq
      exact hi heq
    rw [Function.update_of_ne hi]
    apply Bool.eq_iff_iff.mpr
    simp only [rankMask,decide_eq_true_eq]
    omega

def rankPaddedLog (n : ℕ) (h : Fin n → ℝ) (K : ℕ) (B Λ : ℝ) : ℝ := cutLog n h (rankMask n h K) B Λ

def rankPaddedPotential (n : ℕ) (h : Fin n → ℝ) (K : ℕ) (B Λ : ℝ) : ℝ := cutPotential n h (rankMask n h K) B Λ

def rankPaddedWeight (n : ℕ) (h : Fin n → ℝ) (K : ℕ) (B : ℝ) : ℝ := (rankAt n (rankedValue n h) K-B)^Silver.nu

def rankPaddedGain (n : ℕ) (h : Fin n → ℝ) (K : ℕ) (B Λ : ℝ) : ℝ :=
  rankPaddedLog n h K B Λ-rankPaddedLog n h (K+1) B Λ

def rankPaddedExcess (n : ℕ) (h : Fin n → ℝ) (K : ℕ) (B Λ : ℝ) : ℝ :=
  Silver.coefficient*rankPaddedWeight n h K B*rankPaddedGain n h K B Λ-
    (rankPaddedPotential n h K B Λ-rankPaddedPotential n h (K+1) B Λ)

/-- Each actual ranked insertion has exactly the local signed gap masses
used by max-plus excess, and its actual excess is nonnegative. -/
theorem rankPaddedExcess_nonnegative (n K : ℕ) (h : Fin n → ℝ) (B Λ : ℝ)
    (hK : K<n) (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hstep : B < rankedValue n h ⟨K,hK⟩) :
    0 ≤ rankPaddedExcess n h K B Λ := by
  let σ := rankOrder n h
  let j : Fin n := σ ⟨K,hK⟩
  have hraw : h j=rankedValue n h ⟨K,hK⟩ := by
    have hp : 0 ≤ h j := by
      change B < max (h j) 0 at hstep
      rcases lt_max_iff.mp hstep with hp | hp <;> linarith
    exact (max_eq_left hp).symm
  have hj : rankMask n h K j=false := by simp [rankMask,j,σ]
  have hselected : ∀ i, rankMask n h K i=true → B < h i := by
    intro i hi
    have hri : ((rankOrder n h).symm i).val<K := by simpa [rankMask] using hi
    have hmono := rankedValue_antitone n h (show (rankOrder n h).symm i ≤ ⟨K,hK⟩ from hri.le)
    simp only [rankedValue,Equiv.apply_symm_apply] at hmono
    have hmax : B < max (h i) 0 := hstep.trans_le hmono
    rcases lt_max_iff.mp hmax with hh | hz
    · exact hh
    · linarith
  obtain ⟨left,right,pad,hpad,hlog,hpot,hE⟩ := actual_cut_insertion n h (rankMask n h K) j hj B Λ hB hΛ hselected (by rw [hraw]; exact hstep)
  have hmask : Function.update (rankMask n h K) j true=rankMask n h (K+1) :=
    (rankMask_succ_update n K h hK).symm
  rw [hmask] at hlog hpot
  unfold rankPaddedExcess rankPaddedWeight rankPaddedGain rankPaddedLog rankPaddedPotential
  rw [rankAt,dif_pos hK,hlog,hpot,← hraw]
  linarith

/-- The Abel recurrence holds for the actual ranked cut states by their
proved local insertion accounting. -/
theorem rankPadded_energy_recurrence (n K : ℕ) (h : Fin n → ℝ) (B Λ : ℝ) :
    rankPaddedPotential n h K B Λ-rankPaddedPotential n h (K+1) B Λ=
      Silver.coefficient*rankPaddedWeight n h K B*rankPaddedGain n h K B Λ-rankPaddedExcess n h K B Λ := by
  unfold rankPaddedExcess
  ring

end
end SilverAudit.Bands
