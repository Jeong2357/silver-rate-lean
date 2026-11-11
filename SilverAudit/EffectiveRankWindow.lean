-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RankThresholdLog

namespace SilverAudit.Bands
open Set
noncomputable section
set_option maxHeartbeats 2200000

def effectiveRankWindow (n : ℕ) (h : Fin n → ℝ) (B L H : ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => B < rankedValue n h i ∧ Real.log (rankedValue n h i-B) ∈ Icc L H)

theorem effectiveRankWindow_interval (n : ℕ) (h : Fin n → ℝ) (B L H : ℝ)
    (hS : (effectiveRankWindow n h B L H).Nonempty) :
    ∃ a m : ℕ,a+m<n ∧ effectiveRankWindow n h B L H=
      Finset.univ.filter (fun i : Fin n => a ≤ i.val ∧ i.val ≤ a+m) ∧
      ∀ i : Fin n,a ≤ i.val → i.val ≤ a+m →
        B < rankedValue n h i ∧ Real.log (rankedValue n h i-B) ∈ Icc L H := by
  classical
  let S := effectiveRankWindow n h B L H
  obtain ⟨lo,hlo,hmin⟩ := Finset.exists_mem_eq_inf' hS (fun i : Fin n => i.val)
  obtain ⟨hi,hhi,hmax⟩ := Finset.exists_mem_eq_sup' hS (fun i : Fin n => i.val)
  have hminBound : ∀ i ∈ S,lo.val ≤ i.val := by
    intro i hi
    rw [← hmin]
    exact Finset.inf'_le _ hi
  have hmaxBound : ∀ i ∈ S,i.val ≤ hi.val := by
    intro i hi
    rw [← hmax]
    exact Finset.le_sup' _ hi
  have horder : lo.val ≤ hi.val := hminBound hi hhi
  let a := lo.val
  let m := hi.val-lo.val
  have hsum : a+m=hi.val := by dsimp [a,m]; omega
  have hinside : ∀ i : Fin n,a ≤ i.val → i.val ≤ a+m →
      B < rankedValue n h i ∧ Real.log (rankedValue n h i-B) ∈ Icc L H := by
    intro i hai hib
    have hloMem := (Finset.mem_filter.mp hlo).2
    have hhiMem := (Finset.mem_filter.mp hhi).2
    have hlowVal : rankedValue n h hi ≤ rankedValue n h i :=
      rankedValue_antitone n h (show i ≤ hi from by change i.val ≤ hi.val; omega)
    have hhighVal : rankedValue n h i ≤ rankedValue n h lo :=
      rankedValue_antitone n h (show lo ≤ i from hai)
    have hip : B < rankedValue n h i := hhiMem.1.trans_le hlowVal
    have hloglo := Real.log_le_log (sub_pos.mpr hhiMem.1) (sub_le_sub_right hlowVal B)
    have hloghi := Real.log_le_log (sub_pos.mpr hip) (sub_le_sub_right hhighVal B)
    exact ⟨hip,⟨hhiMem.2.1.trans hloglo,hloghi.trans hloMem.2.2⟩⟩
  refine ⟨a,m,by rw [hsum]; exact hi.isLt,?_,hinside⟩
  ext i
  constructor
  · intro hiS
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,hminBound i hiS,by rw [hsum]; exact hmaxBound i hiS⟩
  · intro hiI
    obtain ⟨hai,hib⟩ := (Finset.mem_filter.mp hiI).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,hinside i hai hib⟩

/-- Threshold telescoping restricted to the actual finite effective window. -/
theorem effectiveRankLog_window (n : ℕ) (h : Fin n → ℝ) (B Λ L H y : ℝ) (hy : y ∈ Icc L H) :
    effectiveRankLog n h B Λ y=effectiveRankLog n h B Λ H-
      ∑ i ∈ effectiveRankWindow n h B L H,
        if y < Real.log (rankedValue n h i-B) then rankPaddedGain n h i.val B Λ else 0 := by
  classical
  rw [effectiveRankLog_difference n h B Λ y H hy.2,effectiveRankWindow,Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hiB : B < rankedValue n h i
  · by_cases hL : L ≤ Real.log (rankedValue n h i-B)
    · by_cases hH : Real.log (rankedValue n h i-B) ≤ H <;> simp [hiB,hL,hH]
    · have hyi : ¬ y < Real.log (rankedValue n h i-B) := by linarith [hy.1]
      simp [hiB,hL,hyi]
  · simp [hiB]

end
end SilverAudit.Bands
