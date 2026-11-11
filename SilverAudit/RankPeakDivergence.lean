-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.SmallRankPeakCost

namespace SilverAudit.Bands
open Capacity Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000

/-- Every remaining-rank envelope exceeds every fixed multiple of n,
eventually along an actual endpoint counterexample. -/
theorem counterexample_rank_envelope_growth (S : CounterexampleSequence) (ε A : ℝ)
    (hε : 0 < ε) (hA : 0 < A) :
    ∀ᶠ k in atTop, ∀ W : ℝ, 0 ≤ W →
      (∀ i : Fin (S.schedules k).length,
        rankPrefixLength (S.schedules k).length (rankedValue (S.schedules k).length (fun j => (S.schedules k)[j.val]))
          (counterPadding S k) ε ≤ i.val →
        ((i.val : ℝ)+1)*(rankedValue (S.schedules k).length (fun j => (S.schedules k)[j.val]) i)^Silver.nu ≤ W) →
      A*((S.schedules k).length : ℝ) < W := by
  obtain ⟨C,hC,hcost⟩ := small_rank_peak_cost A ε hA hε
  filter_upwards [(counterPadding_tendsto S).eventually_ge_atTop 4,
    counterexample_cut_growth S (C+1) (by linarith)] with k hpad hfloor
  intro W hW0 hW
  by_contra hbad
  have hWA : W ≤ A*((S.schedules k).length : ℝ) := le_of_not_gt hbad
  have hmin := hcost (S.schedules k).length (fun i => (S.schedules k)[i.val]) W hpad hW0 hWA hW
  have hp0 : 0 < counterPadding S k := by linarith
  change Capacity.minimumValue (S.schedules k).length
    (fun i => max ((S.schedules k)[i.val]) 0) (counterPadding S k) ≤ C*counterPadding S k at hmin
  nlinarith

/-- This is W/n -> infinity, stated uniformly over every choice of maximizing
remaining rank, so no selection convention is hidden in the limit. -/
theorem counterexample_rank_peak_growth (S : CounterexampleSequence) (ε A : ℝ)
    (hε : 0 < ε) (hA : 0 < A) :
    ∀ᶠ k in atTop, ∀ r : Fin (S.schedules k).length,
      (∀ i : Fin (S.schedules k).length,
        rankPrefixLength (S.schedules k).length (rankedValue (S.schedules k).length (fun j => (S.schedules k)[j.val]))
          (counterPadding S k) ε ≤ i.val →
        ((i.val : ℝ)+1)*(rankedValue (S.schedules k).length (fun j => (S.schedules k)[j.val]) i)^Silver.nu ≤
          ((r.val : ℝ)+1)*(rankedValue (S.schedules k).length (fun j => (S.schedules k)[j.val]) r)^Silver.nu) →
      A*((S.schedules k).length : ℝ) <
        ((r.val : ℝ)+1)*(rankedValue (S.schedules k).length (fun j => (S.schedules k)[j.val]) r)^Silver.nu := by
  filter_upwards [counterexample_rank_envelope_growth S ε A hε hA] with k hk
  intro r hr
  exact hk _ (mul_nonneg (by positivity) (Real.rpow_nonneg (rankedValue_nonnegative _ _ _) _)) hr

/-- The logarithm X=log(a_r) tends to infinity, uniformly over every remaining
rank maximizer. -/
theorem counterexample_rank_peak_log_growth (S : CounterexampleSequence) (ε T : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ r : Fin (S.schedules k).length,
      (∀ i : Fin (S.schedules k).length,
        rankPrefixLength (S.schedules k).length (rankedValue (S.schedules k).length (fun j => (S.schedules k)[j.val]))
          (counterPadding S k) ε ≤ i.val →
        ((i.val : ℝ)+1)*(rankedValue (S.schedules k).length (fun j => (S.schedules k)[j.val]) i)^Silver.nu ≤
          ((r.val : ℝ)+1)*(rankedValue (S.schedules k).length (fun j => (S.schedules k)[j.val]) r)^Silver.nu) →
      T < Real.log (rankedValue (S.schedules k).length (fun j => (S.schedules k)[j.val]) r) := by
  let A := (Real.exp T)^Silver.nu
  have hA : 0 < A := Real.rpow_pos_of_pos (Real.exp_pos T) _
  filter_upwards [counterexample_rank_peak_growth S ε A hε hA] with k hk
  intro r hr
  have hgrowth := hk r hr
  let a := rankedValue (S.schedules k).length (fun j => (S.schedules k)[j.val]) r
  have ha0 : 0 ≤ a := rankedValue_nonnegative _ _ _
  have hn0 : 0 ≤ ((S.schedules k).length : ℝ) := Nat.cast_nonneg _
  have hrn : (r.val : ℝ)+1 ≤ ((S.schedules k).length : ℝ) := by exact_mod_cast Nat.succ_le_of_lt r.isLt
  have ha : 0 < a := by
    by_contra hna
    have haz : a=0 := le_antisymm (le_of_not_gt hna) ha0
    change A*((S.schedules k).length : ℝ) < ((r.val : ℝ)+1)*a^Silver.nu at hgrowth
    rw [haz,Real.zero_rpow Silver.nu_positive.ne',mul_zero] at hgrowth
    nlinarith [mul_nonneg hA.le hn0]
  by_contra hlog
  have halog : Real.log a ≤ T := le_of_not_gt hlog
  have hab : a ≤ Real.exp T := (Real.log_le_iff_le_exp ha).mp halog
  have hpow := Real.rpow_le_rpow ha0 hab Silver.nu_positive.le
  have h1 := mul_le_mul_of_nonneg_left hpow hn0
  have h2 := mul_le_mul_of_nonneg_right hrn (Real.rpow_nonneg ha0 Silver.nu)
  change A*((S.schedules k).length : ℝ) < ((r.val : ℝ)+1)*a^Silver.nu at hgrowth
  dsimp only [A] at hgrowth
  nlinarith

end
end SilverAudit.Bands
