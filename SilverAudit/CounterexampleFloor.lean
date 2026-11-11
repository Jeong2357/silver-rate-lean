-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CounterexampleSequence
import SilverAudit.RankOrder

namespace SilverAudit.Bands
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1600000

def counterPadding (S : CounterexampleSequence) (k : ℕ) : ℝ :=
  ((S.schedules k).length : ℝ)^Problem.silverExponent

theorem counterPadding_tendsto (S : CounterexampleSequence) : Tendsto (counterPadding S) atTop atTop := by
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).comp S.lengths_escape
  exact (tendsto_rpow_atTop silverExponent_positive).comp hn

theorem counterPadding_error_zero (S : CounterexampleSequence) :
    Tendsto (fun k => counterPadding S k*(Problem.worstCase (S.schedules k)).toReal) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun k =>
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) ENNReal.toReal_nonneg)) _ S.normalized_error_zero
  apply Eventually.of_forall
  intro k
  have hp := Real.rpow_le_rpow (Nat.cast_nonneg (S.schedules k).length)
    (by linarith : ((S.schedules k).length : ℝ) ≤ ((S.schedules k).length : ℝ)+1) silverExponent_positive.le
  exact mul_le_mul_of_nonneg_right hp ENNReal.toReal_nonneg

/-- The paper's mixed floor is derived eventually from an actual endpoint
counterexample, rather than imposed on cut costs. -/
theorem counterexample_minimum_floor (S : CounterexampleSequence) :
    ∀ᶠ k in atTop, 2 ≤ counterPadding S k ∧
      counterPadding S k ≤ Capacity.minimumValue (S.schedules k).length
        (fun i => max ((S.schedules k)[i.val]) 0) (counterPadding S k) := by
  filter_upwards [(counterPadding_tendsto S).eventually_ge_atTop 2,
    (counterPadding_error_zero S).eventually_lt_const (by norm_num : (0 : ℝ) < 1/2)] with k hpad hsmall
  have hpad0 : 0 < counterPadding S k := by linarith
  have hr : (Problem.worstCase (S.schedules k)).toReal ≤ 1/(2*counterPadding S k) := by
    apply (le_div_iff₀ (by linarith : 0 < 2*counterPadding S k)).mpr
    nlinarith
  have her : Problem.worstCase (S.schedules k) ≤ ENNReal.ofReal (1/(2*counterPadding S k)) := by
    rw [← ENNReal.ofReal_toReal (S.finite_error k)]
    exact ENNReal.ofReal_le_ofReal hr
  have hs : List.ofFn (fun i : Fin (S.schedules k).length => (S.schedules k)[i.val])=S.schedules k :=
    List.ofFn_getElem
  have hf := Capacity.small_error_minimum_floor (S.schedules k).length
    (fun i => (S.schedules k)[i.val]) (counterPadding S k) hpad (by simpa only [hs] using her)
  exact ⟨hpad,hf⟩

end
end SilverAudit.Bands
