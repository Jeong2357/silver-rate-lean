-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.PhiRegularity

namespace SilverAudit.Capacity
open Set SilverAudit.ArcCost
noncomputable section
set_option maxHeartbeats 1000000

def insertionFactor (l r h : ℝ) : ℝ := phi l*phi r/((h-2)*phi (l+h+r))

theorem insertionFactor_positive (l r h : ℝ) (hl : 0 ≤ l) (hr : 0 ≤ r) (hh : 2 < h) :
    0 < insertionFactor l r h :=
  div_pos (mul_pos (phi_positive l hl) (phi_positive r hr))
    (mul_pos (sub_pos.mpr hh) (phi_positive _ (by linarith)))

theorem insertionFactor_comm (l r h : ℝ) : insertionFactor l r h=insertionFactor r l h := by
  unfold insertionFactor
  rw [show l+h+r=r+h+l by ring]
  ring

/-- The strict mass monotonicity behind logarithmic submodularity of cuts. -/
theorem insertionFactor_left (l r h δ : ℝ) (hl : 0 ≤ l) (hr : 0 ≤ r) (hh : 2 < h) (hδ : 0 < δ) :
    insertionFactor l r h < insertionFactor (l+δ) r h := by
  have hinc := logPhi_decreasing_increment l (l+h+r) δ hl (by linarith) hδ
  have htot : l+h+r+δ=(l+δ)+h+r := by ring
  change Real.log (phi (l+h+r+δ))-Real.log (phi (l+h+r)) <
    Real.log (phi (l+δ))-Real.log (phi l) at hinc
  rw [htot] at hinc
  have hp1 := phi_positive l hl
  have hp2 := phi_positive (l+h+r) (by linarith)
  have hp3 := phi_positive (l+δ) (by linarith)
  have hp4 := phi_positive ((l+δ)+h+r) (by linarith)
  have hlog : Real.log (phi l/phi (l+h+r)) < Real.log (phi (l+δ)/phi ((l+δ)+h+r)) := by
    rw [Real.log_div hp1.ne' hp2.ne',Real.log_div hp3.ne' hp4.ne']
    linarith
  have hratio := (Real.log_lt_log_iff (div_pos hp1 hp2) (div_pos hp3 hp4)).mp hlog
  have hmul := mul_lt_mul_of_pos_left hratio (div_pos (phi_positive r hr) (sub_pos.mpr hh))
  have he (x : ℝ) : insertionFactor x r h=(phi r/(h-2))*(phi x/phi (x+h+r)) := by
    unfold insertionFactor
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he l,he (l+δ)]
  exact hmul

theorem insertionFactor_right (l r h δ : ℝ) (hl : 0 ≤ l) (hr : 0 ≤ r) (hh : 2 < h) (hδ : 0 < δ) :
    insertionFactor l r h < insertionFactor l (r+δ) h := by
  rw [insertionFactor_comm l r h,insertionFactor_comm l (r+δ) h]
  exact insertionFactor_left r l h δ hr hl hh hδ

theorem insertionFactor_mono (l r L R h : ℝ) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hlL : l ≤ L) (hrR : r ≤ R) (hh : 2 < h) : insertionFactor l r h ≤ insertionFactor L R h := by
  have h1 : insertionFactor l r h ≤ insertionFactor L r h := by
    rcases eq_or_lt_of_le hlL with he | hlt
    · rw [he]
    · have h := insertionFactor_left l r h (L-l) hl hr hh (sub_pos.mpr hlt)
      rw [add_sub_cancel] at h
      exact h.le
  have h2 : insertionFactor L r h ≤ insertionFactor L R h := by
    rcases eq_or_lt_of_le hrR with he | hlt
    · rw [he]
    · have h := insertionFactor_right L r h (R-r) (hl.trans hlL) hr hh (sub_pos.mpr hlt)
      rw [add_sub_cancel] at h
      exact h.le
  exact h1.trans h2

end
end SilverAudit.Capacity
