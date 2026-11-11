-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CounterexampleFloor

namespace SilverAudit.Bands
open Capacity Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1600000

theorem small_error_scaled_floor (n : ℕ) (h : Fin n → ℝ) (Λ B : ℝ)
    (hΛ : 2 ≤ Λ) (hB : 0 < B)
    (herror : Problem.worstCase (List.ofFn h) ≤ ENNReal.ofReal (1/(2*B^2*Λ))) :
    B*Λ ≤ minimumValue n (fun i => max (h i) 0) Λ := by
  have hΛ0 : 0 < Λ := by linarith
  have hpos := minimumValue_positive n (fun i => max (h i) 0) Λ
  have hbound := (minimum_worstCase_lower n h Λ (by linarith)).trans herror
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_ofReal (div_nonneg (by linarith) (sq_nonneg _)),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/(2*B^2*Λ))] at hr
  have hprod := (div_le_div_iff₀ (sq_pos_of_pos hpos) (by positivity : 0 < 2*B^2*Λ)).mp hr
  have haux : B^2*Λ^2 ≤ 2*B^2*Λ*(Λ-1) := by
    have hh := mul_nonneg (sq_nonneg B) (mul_nonneg hΛ0.le (show 0 ≤ Λ-2 by linarith))
    nlinarith
  have hBs : 0 < B*Λ := mul_pos hB hΛ0
  nlinarith

/-- Every fixed multiple of lambda is eventually below the actual minimal
cut cost. This strengthening of the mixed floor is needed for W/n divergence. -/
theorem counterexample_cut_growth (S : CounterexampleSequence) (B : ℝ) (hB : 0 < B) :
    ∀ᶠ k in atTop, B*counterPadding S k ≤
      minimumValue (S.schedules k).length (fun i => max ((S.schedules k)[i.val]) 0) (counterPadding S k) := by
  filter_upwards [(counterPadding_tendsto S).eventually_ge_atTop 2,
    (counterPadding_error_zero S).eventually_lt_const (by positivity : (0 : ℝ) < 1/(2*B^2))] with k hpad hsmall
  have hp0 : 0 < counterPadding S k := by linarith
  have hr : (Problem.worstCase (S.schedules k)).toReal ≤ 1/(2*B^2*counterPadding S k) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*B^2*counterPadding S k)).mpr
    have hh := (le_div_iff₀ (by positivity : 0 < 2*B^2)).mp hsmall.le
    nlinarith
  have her : Problem.worstCase (S.schedules k) ≤ ENNReal.ofReal (1/(2*B^2*counterPadding S k)) := by
    rw [← ENNReal.ofReal_toReal (S.finite_error k)]
    exact ENNReal.ofReal_le_ofReal hr
  have hs : List.ofFn (fun i : Fin (S.schedules k).length => (S.schedules k)[i.val])=S.schedules k := List.ofFn_getElem
  exact small_error_scaled_floor (S.schedules k).length (fun i => (S.schedules k)[i.val])
    (counterPadding S k) B hpad hB (by simpa only [hs] using her)

end
end SilverAudit.Bands
