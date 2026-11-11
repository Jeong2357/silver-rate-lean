-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RankPrefix

namespace SilverAudit.Bands
open Capacity Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1600000

theorem all_large_cost_le_phi (n : ℕ) (h : Fin n → ℝ) (Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hh : ∀ i, ArcCost.phi 0+2 ≤ h i) :
    realCutCost n h (fun _ => true) 0 Λ ≤ ArcCost.phi Λ := by
  induction n with
  | zero => simp [realCutCost]
  | succ n ih =>
    have hφ := ArcCost.phi_positive 0 (by norm_num)
    have hden : 0 < h 0-2 := by linarith [hh 0]
    have hcoef : ArcCost.phi 0/(h 0-2) ≤ 1 := (div_le_one hden).mpr (by linarith [hh 0])
    have hcoef0 : 0 ≤ ArcCost.phi 0/(h 0-2) := div_nonneg hφ.le hden.le
    have htail := ih (fun i => h i.succ) (fun i => hh i.succ)
    rw [realCutCost,if_pos rfl]
    have hm := mul_le_mul_of_nonneg_left htail hcoef0
    have hm' := mul_le_mul_of_nonneg_right hcoef (ArcCost.phi_positive Λ hΛ).le
    linarith

/-- A positive mixed floor excludes a schedule all of whose steps are much
larger than its terminal padding. -/
theorem minimum_floor_has_small_step (n : ℕ) (h : Fin (n+1) → ℝ) (Λ : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hΛ : 4*ArcCost.phi 0+2 ≤ Λ)
    (hfloor : Λ ≤ minimumValue (n+1) h Λ) : ∃ i, h i ≤ Λ := by
  by_contra hn
  have hφ := ArcCost.phi_positive 0 (by norm_num)
  have hlarge : ∀ i, Λ < h i := fun i => lt_of_not_ge (fun hi => hn ⟨i,hi⟩)
  have he : Eligible (n+1) h (fun _ => true) := fun i _ => by linarith [hlarge i]
  have hmin := minimumValue_le_cost (n+1) h (fun _ => true) Λ hh (by linarith) he
  rw [realCutCost,if_pos rfl] at hmin
  have hden : 0 < h 0-2 := by linarith [hlarge 0]
  have hcoef : ArcCost.phi 0/(h 0-2) ≤ 1/4 := (div_le_iff₀ hden).mpr (by linarith [hlarge 0])
  have htail := all_large_cost_le_phi n (fun i => h i.succ) Λ (by linarith)
    (fun i => by linarith [hlarge i.succ])
  have hm := mul_le_mul_of_nonneg_left htail (div_nonneg hφ.le hden.le)
  have hm' := mul_le_mul_of_nonneg_right hcoef (ArcCost.phi_positive Λ (by linarith)).le
  have hphiUpper := ArcCost.phi_upper_increment 0 Λ le_rfl (by linarith)
  rw [zero_add] at hphiUpper
  nlinarith

theorem minimum_floor_has_small_step_of_length (n : ℕ) (hn : 1 ≤ n) (h : Fin n → ℝ) (Λ : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hΛ : 4*ArcCost.phi 0+2 ≤ Λ)
    (hfloor : Λ ≤ minimumValue n h Λ) : ∃ i, h i ≤ Λ := by
  cases n with
  | zero => omega
  | succ n => exact minimum_floor_has_small_step n h Λ hh hΛ hfloor

/-- The initial exponential rank prefix is eventually proper along every
actual endpoint counterexample, for any fixed nonnegative epsilon. -/
theorem counterexample_rank_prefix_proper (S : CounterexampleSequence) (ε : ℝ) (hε : 0 ≤ ε) :
    ∀ᶠ k in atTop, rankPrefixLength (S.schedules k).length
      (rankedValue (S.schedules k).length (fun i => (S.schedules k)[i.val])) (counterPadding S k) ε < (S.schedules k).length := by
  filter_upwards [S.lengths_escape.eventually_ge_atTop 1,
    (counterPadding_tendsto S).eventually_ge_atTop (4*ArcCost.phi 0+2),
    counterexample_minimum_floor S] with k hn hpad hfloor
  let n := (S.schedules k).length
  let h : Fin n → ℝ := fun i => (S.schedules k)[i.val]
  let a := rankedValue n h
  let Λ := counterPadding S k
  have hΛ0 : 0 < Λ := by dsimp [Λ]; linarith [ArcCost.phi_positive 0 (by norm_num)]
  change rankPrefixLength n a Λ ε < n
  have hKle := rankPrefixLength_le n a Λ ε
  by_contra hK
  have hKeq : rankPrefixLength n a Λ ε=n := by omega
  have hsmall : ∃ i : Fin n, max (h i) 0 ≤ Λ :=
    minimum_floor_has_small_step_of_length n hn (fun i => max (h i) 0) Λ
      (fun i => le_max_right _ _) hpad hfloor.2
  obtain ⟨i,hi⟩ := hsmall
  let j := (rankOrder n h).symm i
  have hj : a j=max (h i) 0 := by simp [a,rankedValue,j]
  have hbefore := rankPrefix_before n a Λ ε j (by rw [hKeq]; exact j.isLt)
  have he : 1 ≤ Real.exp (ε*((j.val : ℝ)+1)) := Real.one_le_exp_iff.mpr (mul_nonneg hε (by positivity))
  have hmul := mul_le_mul_of_nonneg_left he hΛ0.le
  rw [hj] at hbefore
  nlinarith

end
end SilverAudit.Bands
