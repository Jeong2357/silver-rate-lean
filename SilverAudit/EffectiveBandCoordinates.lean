-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.FullBandBudgets

namespace SilverAudit.Bands
open Set
noncomputable section

/-- The effective-coordinate band selects exactly the original raw-log band. -/
theorem effective_band_iff (a B L H : ℝ) (hB : 0 ≤ B) (hLH : L ≤ H)
    (hBL : B < Real.exp L) :
    (B < a ∧ Real.log (a-B) ∈ Icc (Real.log (Real.exp L-B)) (Real.log (Real.exp H-B))) ↔
    (0 < a ∧ Real.log a ∈ Icc L H) := by
  have hBH : B < Real.exp H := hBL.trans_le (Real.exp_le_exp.mpr hLH)
  constructor
  · rintro ⟨ha,hl,hh⟩
    have hap : 0 < a := lt_of_le_of_lt hB ha
    have hlo := (Real.log_le_log_iff (sub_pos.mpr hBL) (sub_pos.mpr ha)).mp hl
    have hhi := (Real.log_le_log_iff (sub_pos.mpr ha) (sub_pos.mpr hBH)).mp hh
    refine ⟨hap,(Real.le_log_iff_exp_le hap).mpr ?_,(Real.log_le_iff_le_exp hap).mpr ?_⟩ <;> linarith
  · rintro ⟨ha,hl,hh⟩
    have hlo := (Real.le_log_iff_exp_le ha).mp hl
    have hhi := (Real.log_le_iff_le_exp ha).mp hh
    have haB : B < a := hBL.trans_le hlo
    refine ⟨haB,(Real.log_le_log_iff (sub_pos.mpr hBL) (sub_pos.mpr haB)).mpr ?_,
      (Real.log_le_log_iff (sub_pos.mpr haB) (sub_pos.mpr hBH)).mpr ?_⟩ <;> linarith

theorem effective_band_vertices (n : ℕ) (h : Fin n → ℝ) (B L H : ℝ)
    (hB : 0 ≤ B) (hLH : L ≤ H) (hBL : B < Real.exp L) :
    Finset.univ.filter (fun i : Fin n => B < rankedValue n h i ∧
      Real.log (rankedValue n h i-B) ∈ Icc (Real.log (Real.exp L-B)) (Real.log (Real.exp H-B)))=
      logRankWindow n h L H := by
  classical
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,logRankWindow]
  exact effective_band_iff _ _ _ _ hB hLH hBL

end
end SilverAudit.Bands
