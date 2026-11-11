-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.IntervalMeanChoice

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 2800000

/-- The effective-coordinate map expands interval lengths. This supplies
both the mean-selection window and the enlarged-band sliding margin. -/
theorem effective_interval_expansion (B L H : ℝ) (hB : 0 ≤ B) (hLH : L ≤ H) (hBL : B < Real.exp L) :
    H-L ≤ Real.log (Real.exp H-B)-Real.log (Real.exp L-B) := by
  have hA : 0 < Real.exp L-B := sub_pos.mpr hBL
  have hq : 0 < Real.exp (H-L) := Real.exp_pos _
  have hq1 : 1 ≤ Real.exp (H-L) := Real.one_le_exp_iff.mpr (sub_nonneg.mpr hLH)
  have he : Real.exp H=Real.exp (H-L)*Real.exp L := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hBq := mul_le_mul_of_nonneg_right hq1 hB
  have hprod : Real.exp (H-L)*(Real.exp L-B) ≤ Real.exp H-B := by nlinarith
  have hlog := Real.log_le_log (mul_pos hq hA) hprod
  rw [Real.log_mul hq.ne' hA.ne',Real.log_exp] at hlog
  linarith

theorem effective_band_selection_length (B u ξ : ℝ) (hB : 0 ≤ B) (hu : 0 ≤ u) (hξ : 0 ≤ ξ)
    (hBu : B < Real.exp u) :
    ξ*u ≤ Real.log (Real.exp ((1+ξ)*u)-B)-Real.log (Real.exp u-B) := by
  have hh := effective_interval_expansion B u ((1+ξ)*u) hB (by nlinarith) hBu
  nlinarith

end
end SilverAudit.Bands
