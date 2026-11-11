-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RankPeakDivergence

namespace SilverAudit.Bands
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000

def shiftCounterexample (S : CounterexampleSequence) (N : ℕ) : CounterexampleSequence where
  schedules := fun k => S.schedules (k+N)
  finite_error := fun k => S.finite_error (k+N)
  lengths_escape := S.lengths_escape.comp (tendsto_add_atTop_nat N)
  normalized_error_zero := S.normalized_error_zero.comp (tendsto_add_atTop_nat N)

/-- Canonical actual rank data after discarding a finite initial segment.
The small epsilon, prefix, permutation and maximizing ranks are all constructed. -/
structure CounterexampleRanks where
  sequence : CounterexampleSequence
  epsilon : ℝ
  epsilon_positive : 0 < epsilon
  epsilon_small : epsilon < Silver.minimum/(2*Silver.coefficient)
  padding_large : ∀ k, 4 ≤ counterPadding sequence k
  proper : ∀ k, rankPrefixLength (sequence.schedules k).length
    (rankedValue (sequence.schedules k).length (fun i => (sequence.schedules k)[i.val]))
    (counterPadding sequence k) epsilon < (sequence.schedules k).length
  rank : (k : ℕ) → Fin (sequence.schedules k).length
  after_prefix : ∀ k, rankPrefixLength (sequence.schedules k).length
    (rankedValue (sequence.schedules k).length (fun i => (sequence.schedules k)[i.val]))
    (counterPadding sequence k) epsilon ≤ (rank k).val
  maximal : ∀ k, ∀ i : Fin (sequence.schedules k).length,
    rankPrefixLength (sequence.schedules k).length
      (rankedValue (sequence.schedules k).length (fun j => (sequence.schedules k)[j.val]))
      (counterPadding sequence k) epsilon ≤ i.val →
    ((i.val : ℝ)+1)*(rankedValue (sequence.schedules k).length (fun j => (sequence.schedules k)[j.val]) i)^Silver.nu ≤
      (((rank k).val : ℝ)+1)*(rankedValue (sequence.schedules k).length (fun j => (sequence.schedules k)[j.val]) (rank k))^Silver.nu
  log_cap : ∀ k, Real.log (rankedValue (sequence.schedules k).length
    (fun j => (sequence.schedules k)[j.val]) (rank k)/counterPadding sequence k) ≤ epsilon*(((rank k).val : ℝ)+1)

theorem exists_counterexample_ranks (S : CounterexampleSequence) : Nonempty CounterexampleRanks := by
  classical
  let ε := min 1 (Silver.minimum/(4*Silver.coefficient))
  have hε : 0 < ε := lt_min (by norm_num) (div_pos Silver.minimum_positive (by linarith [Silver.coefficient_positive]))
  have hεsmall : ε < Silver.minimum/(2*Silver.coefficient) := by
    have hεle : ε ≤ Silver.minimum/(4*Silver.coefficient) := min_le_right _ _
    have hmargin : Silver.minimum/(4*Silver.coefficient) < Silver.minimum/(2*Silver.coefficient) := by
      apply (div_lt_div_iff₀ (by linarith [Silver.coefficient_positive]) (by linarith [Silver.coefficient_positive])).mpr
      nlinarith [mul_pos Silver.minimum_positive Silver.coefficient_positive]
    exact hεle.trans_lt hmargin
  have hevent := (counterexample_rank_prefix_proper S ε hε.le).and
    ((counterPadding_tendsto S).eventually_ge_atTop 4)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hevent
  let S' := shiftCounterexample S N
  have hproper (k : ℕ) : rankPrefixLength (S'.schedules k).length
      (rankedValue (S'.schedules k).length (fun i => (S'.schedules k)[i.val]))
      (counterPadding S' k) ε < (S'.schedules k).length := (hN (k+N) (by omega)).1
  have hpad (k : ℕ) : 4 ≤ counterPadding S' k := (hN (k+N) (by omega)).2
  have hpeak (k : ℕ) := rank_peak (S'.schedules k).length
    (rankedValue (S'.schedules k).length (fun i => (S'.schedules k)[i.val])) (counterPadding S' k) ε
    (rankedValue_nonnegative _ _) (rankedValue_antitone _ _) (by linarith [hpad k]) hε.le (hproper k)
  choose r hafter hmax hlog using hpeak
  exact ⟨⟨S',ε,hε,hεsmall,hpad,hproper,r,hafter,hmax,hlog⟩⟩

def rankW (D : CounterexampleRanks) (k : ℕ) : ℝ :=
  (((D.rank k).val : ℝ)+1)*(rankedValue (D.sequence.schedules k).length
    (fun j => (D.sequence.schedules k)[j.val]) (D.rank k))^Silver.nu

def rankX (D : CounterexampleRanks) (k : ℕ) : ℝ :=
  Real.log (rankedValue (D.sequence.schedules k).length (fun j => (D.sequence.schedules k)[j.val]) (D.rank k))

theorem rankW_div_length_tendsto (D : CounterexampleRanks) :
    Tendsto (fun k => rankW D k/((D.sequence.schedules k).length : ℝ)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro A
  let B := max A 1
  have hB : 0 < B := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)
  filter_upwards [counterexample_rank_peak_growth D.sequence D.epsilon B D.epsilon_positive hB,
    D.sequence.lengths_escape.eventually_ge_atTop 1] with k hk hn
  have hg := hk (D.rank k) (D.maximal k)
  have hnR : 0 < ((D.sequence.schedules k).length : ℝ) := by exact_mod_cast (show 0 < (D.sequence.schedules k).length by omega)
  have hquot : B < rankW D k/((D.sequence.schedules k).length : ℝ) := (lt_div_iff₀ hnR).mpr (by simpa [rankW] using hg)
  exact (le_max_left A 1).trans hquot.le

theorem rankX_tendsto (D : CounterexampleRanks) : Tendsto (rankX D) atTop atTop := by
  apply tendsto_atTop.mpr
  intro T
  filter_upwards [counterexample_rank_peak_log_growth D.sequence D.epsilon T D.epsilon_positive] with k hk
  exact (hk (D.rank k) (D.maximal k)).le

end
end SilverAudit.Bands
