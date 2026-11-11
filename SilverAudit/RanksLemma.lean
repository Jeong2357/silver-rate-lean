-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CounterexampleRankPlateau

namespace SilverAudit.Bands
open Filter Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 2000000

/-- Every sufficiently small prescribed epsilon is supported, and the rank
data refer to a finite shift of the given actual counterexample sequence. -/
theorem counterexample_ranks_for_epsilon (S : CounterexampleSequence) (ε : ℝ)
    (hε : 0 < ε) (hεsmall : ε < Silver.minimum/(2*Silver.coefficient)) :
    ∃ (N : ℕ) (D : CounterexampleRanks), D.sequence=shiftCounterexample S N ∧ D.epsilon=ε := by
  classical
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
  exact ⟨N,⟨S',ε,hε,hεsmall,hpad,hproper,r,hafter,hmax,hlog⟩,rfl,rfl⟩

/-- The full ranks lemma: actual positive steps with chronological tie order,
proper maximal initial prefix, maximizing remaining rank and logarithmic cap
are stored in D; the divergence, long plateau and largest-step growth are
proved below for a finite shift of the prescribed counterexample. -/
theorem ranks_lemma (S : CounterexampleSequence) (ε : ℝ) (hε : 0 < ε)
    (hεsmall : ε < Silver.minimum/(2*Silver.coefficient)) :
    ∃ (N : ℕ) (D : CounterexampleRanks) (κ c0 : ℝ),
      D.sequence=shiftCounterexample S N ∧ D.epsilon=ε ∧ 0 < κ ∧ 0 < c0 ∧
      Tendsto (fun k => rankW D k/((D.sequence.schedules k).length : ℝ)) atTop atTop ∧
      Tendsto (rankX D) atTop atTop ∧
      (∀ᶠ k in atTop,
        (((D.rank k).val : ℝ)+1)*Real.exp (c0*rankX D k) < ((D.sequence.schedules k).length : ℝ)+1 ∧
        ∀ i : Fin (D.sequence.schedules k).length, (D.rank k).val ≤ i.val →
          (i.val : ℝ)+1 ≤ (((D.rank k).val : ℝ)+1)*Real.exp (c0*rankX D k) →
          κ*rankW D k ≤ ((i.val : ℝ)+1)*(rankedValue (D.sequence.schedules k).length
            (fun j => (D.sequence.schedules k)[j.val]) i)^Silver.nu) ∧
      (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, ∀ i : Fin (D.sequence.schedules k).length,
        max ((D.sequence.schedules k)[i.val]) 0 ≤ C*((D.sequence.schedules k).length : ℝ)^(Problem.silverExponent+2*δ)) := by
  obtain ⟨N,D,hseq,hde⟩ := counterexample_ranks_for_epsilon S ε hε hεsmall
  obtain ⟨κ,hκ,c0,hc0,hplateau⟩ := counterexample_rank_plateau D
  exact ⟨N,D,κ,c0,hseq,hde,hκ,hc0,rankW_div_length_tendsto D,rankX_tendsto D,hplateau,
    fun δ hδ => counterexample_step_growth D.sequence δ hδ⟩

end
end SilverAudit.Bands
