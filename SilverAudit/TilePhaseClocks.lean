-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TilePhaseDrawdown

namespace SilverAudit.Tiles
open Bands HighParameters HighClockMap HighVariation
noncomputable section
set_option maxHeartbeats 4400000

def phasePivotWord (i : Fin 7) : List Bool := treeWords (parentNode (pivotOrder i))

theorem chronological_pivotOrder : ∀ i : Fin 7,chronological (pivotOrder i)=i := by decide +kernel

theorem followingTarget_phaseLeaf (i : Fin 7) : followingTarget (tileBits i.castSucc)=some (phasePivotWord i) := by
  have ht := followingTarget_tileBits [] i.castSucc
  have hc := tileTargets_chronological [] (pivotOrder i)
  rw [chronological_pivotOrder] at hc
  simpa only [List.nil_append,phasePivotWord] using ht.trans hc

def tileGaps (T : ScheduleTree) (v : List Bool) (i : Fin 8) : List ℝ := (T.descend (v++tileBits i)).schedule

def tileSteps (T : ScheduleTree) (v : List Bool) (h : ℝ) (i : Fin 8) : ℝ :=
  if hi : i.val<7 then T.vertexValue (v++phasePivotWord ⟨i.val,hi⟩) else h

theorem tileSteps_castSucc (T : ScheduleTree) (v : List Bool) (h : ℝ) (i : Fin 7) :
    tileSteps T v h i.castSucc=T.vertexValue (v++phasePivotWord i) := by
  unfold tileSteps
  simp only [Fin.val_castSucc,dif_pos i.isLt]

theorem tileSteps_last (T : ScheduleTree) (v : List Bool) (h : ℝ) : tileSteps T v h 7=h := rfl

/-- Original signed gap sums plus their chronological selected pivots
equal the pad-one gap masses plus actual virtual pivots. -/
theorem tile_phase_sum (T : ScheduleTree) (v : List Bool) (h B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1)
    (hgood : ∀ a : List Bool,a.length ≤ 2 → T.IsGood (v++a) B Λ η) (i : Fin 7) :
    (tileGaps T v i.castSucc).sum+tileSteps T v h i.castSucc=
      T.intervalMass (v++tileBits i.castSucc)+T.virtualPivot (v++phasePivotWord i) := by
  rw [tileSteps_castSucc]
  exact selected_gap_sum T v _ _ 2 B Λ η hB hΛ hη (tileBits_length _) (followingTarget_phaseLeaf i) hgood

theorem pivot_actualParameters_phase (T : ScheduleTree) (v : List Bool) (s B Λ η : ℝ)
    (hs : 0<s) (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1)
    (hgood : ∀ a : List Bool,a.length ≤ 2 → T.IsGood (v++a) B Λ η) (i : Fin 7) :
    HighParameters.pivot (actualParameters T v s) i=T.virtualPivot (v++phasePivotWord i)/s := by
  have hh := pivotOf_actualParameters T v s B Λ η hs hB hΛ hη hgood (pivotOrder i)
  rw [pivotOf_eq,chronological_pivotOrder] at hh
  exact hh

theorem tile_gap_clocks (T : ScheduleTree) (v : List Bool) (s B Λ η : ℝ)
    (hs : 0<s) (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1)
    (hgood : ∀ a : List Bool,a.length ≤ 2 → T.IsGood (v++a) B Λ η) (i : Fin 8) :
    gap (actualParameters T v s) i=actualParameters T v s 15*(1+SignedIntervals.prefixMax (tileGaps T v i)) := by
  rw [gap_actualParameters T v s B Λ η hs hB hΛ hη hgood,actualParameters_inverse_scale]
  unfold tileGaps ScheduleTree.intervalMass
  ring

theorem tile_phase_clocks (T : ScheduleTree) (v : List Bool) (s h B Λ η : ℝ)
    (hs : 0<s) (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1)
    (hgood : ∀ a : List Bool,a.length ≤ 2 → T.IsGood (v++a) B Λ η) (i : Fin 7) :
    phase (actualParameters T v s) i=actualParameters T v s 15*((tileGaps T v i.castSucc).sum+tileSteps T v h i.castSucc) := by
  unfold phase
  rw [gap_actualParameters T v s B Λ η hs hB hΛ hη hgood,
    pivot_actualParameters_phase T v s B Λ η hs hB hΛ hη hgood,actualParameters_inverse_scale]
  rw [← add_div,← tile_phase_sum T v h B Λ η hB hΛ hη hgood]
  ring

/-- The last exterior virtual pivot uses the drawdown of the entire
tile, which equals its final rightmost gap drawdown by the proved resets. -/
theorem tile_terminal_clock (T : ScheduleTree) (v : List Bool) (s h B Λ η : ℝ)
    (hs : 0<s) (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1)
    (hgood : ∀ a : List Bool,a.length ≤ 2 → T.IsGood (v++a) B Λ η)
    (hKe : 0<h-1-SignedIntervals.drawdown (T.descend v).schedule) :
    let Ke := h-1-SignedIntervals.drawdown (T.descend v).schedule
    let a2 := clockMass T v 6/Ke
    gap (actualParameters T v s) 7+actualParameters T v s 5/a2=
      actualParameters T v s 15*((tileGaps T v 7).sum+tileSteps T v h 7) := by
  dsimp only
  rw [gap_actualParameters T v s B Λ η hs hB hΛ hη hgood,
    terminal_pivot_actualParameters T v s _ hs hKe,actualParameters_inverse_scale,tileSteps_last]
  have hh := terminal_gap_sum T v 2 B Λ η h hB hΛ hη hgood
  change (tileGaps T v 7).sum+h=T.intervalMass (v++tileBits 7)+(h-1-SignedIntervals.drawdown (T.descend v).schedule) at hh
  rw [← add_div,← hh]
  ring

end
end SilverAudit.Tiles
