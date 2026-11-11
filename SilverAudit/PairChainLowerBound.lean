-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ChronologicalPairChain

namespace SilverAudit.Tiles
open Trajectory Bands SignedIntervals Glue
noncomputable section
set_option maxHeartbeats 5600000

/-- The ordinary cut gaps before the first selected pair are prepended
using one actual gluing potential and the retained positive-source data. -/
theorem PositiveWitness.prepend_arcs {tail : List ℝ} {a : ℝ} (hw : PositiveWitness tail a)
    {k : ℕ} (blocks : Fin k → ArcBlock) :
    ENNReal.ofReal (a*(∏ i : Fin k,((blocks i).b-1)/(blocks i).D)^2) ≤
      Problem.worstCase (blockPrefix blocks (Fin.last k)++tail) := by
  cases k with
  | zero => simpa [blockPrefix] using hw.worstCase
  | succ k =>
    obtain ⟨dim,n,D,hsteps,hD,hz,hg,ha⟩ := hw
    obtain ⟨Q,hQsteps,hQstart,hQpositive,hQvalues⟩ := normalize_positive_data D hD hz hg
    obtain ⟨S,hlocal,hsuffix,hconv,hgrad,hlip⟩ := glue_exists
      (by omega : 1 ≤ k+1) blocks n Q (fun i => (hQpositive i).1) (fun i => (hQpositive i).2) hQstart
    have hb : ‖chainBasis (F := Problem.Space dim) (k+1) 0‖^2=1 := chainBasis_zero_norm_sq
    have hne : chainBasis (F := Problem.Space dim) (k+1) 0 ≠ 0 := by
      intro he
      rw [he,norm_zero,zero_pow (by decide)] at hb
      norm_num at hb
    have hr := Problem.envelope_list_lower_bound S
      (blockPrefix blocks (Fin.last (k+1))++tail) (chainBasis (k+1) 0) hne
    rw [hb,div_one] at hr
    have hval := (hsuffix (Fin.last n)).2
    rw [Fin.val_last,List.take_of_length_le (by simp),hQsteps,hsteps] at hval
    have hperf : a ≤ 2*(Q.d (Fin.last n)+‖Q.g (Fin.last n)‖^2/2) := by
      rw [hQvalues]
      convert ha using 1 <;> ring
    have hm := mul_le_mul_of_nonneg_left hperf (sq_nonneg (amplitudes (k+1) blocks (Fin.last (k+1))))
    have hscalar : a*(amplitudes (k+1) blocks (Fin.last (k+1)))^2 ≤
        2*Moreau.envelope S (SignedPhase.run (blockPrefix blocks (Fin.last (k+1))++tail)
          (Moreau.gradient S) (chainBasis (k+1) 0)) := by
      nlinarith only [hm,hval]
    rw [amplitudes_product] at hscalar
    exact (ENNReal.ofReal_le_ofReal hscalar).trans hr

/-- The global lower bound for every actual finite chain of selected
pairs, its initial ordinary arcs, and the actual terminal Huber suffix. -/
theorem pair_chain_lower_bound {T : ScheduleTree} {u Λ C cstar : ℝ}
    (pairs : List (SourcePair T u Λ C cstar)) {k : ℕ} (front : Fin k → ArcBlock) (tail : List ℝ) :
    ENNReal.ofReal ((1/(1+2*prefixMax tail))*(pairs.map SourcePair.factor).prod*
      Real.exp (pairs.map SourcePair.score).sum*(∏ i : Fin k,((front i).b-1)/(front i).D)^2) ≤
      Problem.worstCase (blockPrefix front (Fin.last k)++pairs.flatMap SourcePair.steps++tail) := by
  have hw := chronological_pair_chain pairs (huber_positiveWitness tail)
  simpa only [List.append_assoc] using hw.prepend_arcs front

end
end SilverAudit.Tiles
