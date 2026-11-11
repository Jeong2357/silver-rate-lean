-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.PaddedLogFloor

namespace SilverAudit.Bands
open Capacity SignedIntervals Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000

theorem rank_padded_log_floor (n K : ℕ) (h : Fin n → ℝ) (B Λ δ : ℝ) (hK : K ≤ n)
    (hB : 2 ≤ B) (hΛ : 2 ≤ Λ) (hδ : 0 ≤ δ)
    (hbig : ∀ i : Fin n, i.val<K → B < rankedValue n h i)
    (hφ : ∀ s : ℝ, 0 ≤ s → ArcCost.phi s ≤ (1+δ)*(s+B))
    (herror : Problem.worstCase (List.ofFn h) ≤ ENNReal.ofReal (1/(2*Λ))) :
    -δ*((K : ℝ)+1) ≤ rankPaddedLog n h K B Λ-Real.log Λ := by
  have hsel : ∀ i, rankMask n h K i=true → B < h i := by
    intro i hi
    have hri : ((rankOrder n h).symm i).val<K := by simpa [rankMask] using hi
    have hmax := hbig ((rankOrder n h).symm i) hri
    simp only [rankedValue,Equiv.apply_symm_apply] at hmax
    rcases lt_max_iff.mp hmax with hh | hz
    · exact hh
    · linarith
  have hf := padded_cut_log_floor n h (rankMask n h K) B Λ δ hB hΛ hδ hsel hφ herror
  rw [rankMask_selected_length n K h hK] at hf
  simpa only [Nat.cast_add,Nat.cast_one,rankPaddedLog] using hf

/-- The actual signed padded rank costs have the uniform O((K+1)/X) floor
along the constructed endpoint counterexample, for every admissible prefix. -/
theorem counterexample_rank_log_floor (D : CounterexampleRanks) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop,
      0 < rankX D k ∧ 2 ≤ Real.exp (rankX D k/2) ∧
      ∀ K : ℕ, K ≤ (D.sequence.schedules k).length →
        (∀ i : Fin (D.sequence.schedules k).length, i.val<K →
          Real.exp (rankX D k/2) < rankedValue (D.sequence.schedules k).length
            (fun j => (D.sequence.schedules k)[j.val]) i) →
        -(C/rankX D k)*((K : ℝ)+1) ≤
          rankPaddedLog (D.sequence.schedules k).length (fun j => (D.sequence.schedules k)[j.val]) K
            (Real.exp (rankX D k/2)) (counterPadding D.sequence k)-Real.log (counterPadding D.sequence k) := by
  obtain ⟨C,hC,X0,hX0,hphi⟩ := ArcCost.phi_padded_upper
  refine ⟨C,hC,?_⟩
  filter_upwards [(rankX_tendsto D).eventually_ge_atTop (max X0 (2*Real.log 2)),
    (counterPadding_error_zero D.sequence).eventually_lt_const (by norm_num : (0 : ℝ) < 1/2)] with k hX hsmall
  have hXbound : X0 ≤ rankX D k := (le_max_left _ _).trans hX
  have hXp : 0 < rankX D k := hX0.trans_le hXbound
  have hB : 2 ≤ Real.exp (rankX D k/2) := by
    have hh := Real.exp_le_exp.mpr (show Real.log 2 ≤ rankX D k/2 by have := (le_max_right X0 (2*Real.log 2)).trans hX; linarith)
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hh
    exact hh
  have hpad := D.padding_large k
  have hpad0 : 0 < counterPadding D.sequence k := by linarith
  have hr : (Problem.worstCase (D.sequence.schedules k)).toReal ≤ 1/(2*counterPadding D.sequence k) :=
    (le_div_iff₀ (by linarith : 0 < 2*counterPadding D.sequence k)).mpr (by nlinarith)
  have her : Problem.worstCase (D.sequence.schedules k) ≤ ENNReal.ofReal (1/(2*counterPadding D.sequence k)) := by
    rw [← ENNReal.ofReal_toReal (D.sequence.finite_error k)]
    exact ENNReal.ofReal_le_ofReal hr
  refine ⟨hXp,hB,fun K hK hbig => ?_⟩
  have hs : List.ofFn (fun j : Fin (D.sequence.schedules k).length => (D.sequence.schedules k)[j.val])=D.sequence.schedules k := List.ofFn_getElem
  exact rank_padded_log_floor (D.sequence.schedules k).length K (fun j => (D.sequence.schedules k)[j.val])
    (Real.exp (rankX D k/2)) (counterPadding D.sequence k) (C/rankX D k) hK hB (by linarith)
    (div_nonneg hC.le hXp.le) hbig (hphi (rankX D k) hXbound) (by simpa only [hs] using her)

end
end SilverAudit.Bands
