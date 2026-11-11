-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TileScoreCoefficients

namespace SilverAudit.Tiles
noncomputable section
set_option maxHeartbeats 4200000

theorem exterior_pivot_log_loss (h d : ℝ) (hh : 4 ≤ h) (hd : 0 ≤ d) (hsmall : d ≤ h/4) :
    -8*d/h ≤ 2*Real.log ((h-1-d)/(h-2)) := by
  have hh0 : 0<h := by linarith
  have hr : 0<h-2 := by linarith
  have ha : 0<h-1-d := by linarith
  by_cases hd1 : d ≤ 1
  · have hratio : 1 ≤ (h-1-d)/(h-2) := (le_div_iff₀ hr).mpr (by linarith)
    have hl : 0 ≤ Real.log ((h-1-d)/(h-2)) := Real.log_nonneg hratio
    have hn : 0 ≤ 8*d/h := div_nonneg (mul_nonneg (by norm_num) hd) hh0.le
    rw [neg_mul,neg_div]
    linarith only [hl,hn]
  · have hlog := Calculus.log_ratio_bound (h-1-d) (h-2) hr (by linarith)
    have habs : |(h-1-d)-(h-2)|=d-1 := by rw [show (h-1-d)-(h-2)=-(d-1) by ring,abs_neg,abs_of_nonneg (by linarith)]
    rw [habs] at hlog
    have hcoeff : (2/(h-2))*(d-1) ≤ 4*d/h := by
      have heq : (2/(h-2))*(d-1)=(2*(d-1))/(h-2) := by ring
      rw [heq]
      apply (div_le_div_iff₀ hr hh0).mpr
      nlinarith only [hh,hd,show 1<d by linarith]
    have hlo := (abs_le.mp (hlog.trans hcoeff)).1
    rw [neg_mul,neg_div]
    rw [show 8*d/h=2*(4*d/h) by ring]
    linarith only [hlo]

theorem exterior_log_correction (h d M P : ℝ) (hh : 4 ≤ h) (hd : 0 ≤ d) (hsmall : d ≤ h/4)
    (hM : 0<M) (hMP : M ≤ P) :
    -8*d/h ≤ 2*Real.log ((h-1-d)/M)+2*Real.log (P/(h-2)) := by
  have hP : 0<P := hM.trans_le hMP
  have hr : 0<h-2 := by linarith
  have ha : 0<h-1-d := by linarith
  have hpos : 0 ≤ Real.log (P/M) := Real.log_nonneg ((le_div_iff₀ hM).mpr (by simpa using hMP))
  have hl := exterior_pivot_log_loss h d hh hd hsmall
  rw [Real.log_div ha.ne' hr.ne'] at hl
  rw [Real.log_div hP.ne' hM.ne'] at hpos
  rw [Real.log_div ha.ne' hM.ne',Real.log_div hP.ne' hr.ne']
  linarith only [hl,hpos]

/-- Exact conversion from the complete virtual-pivot norm product to the
source's phi-normalized bound, with an explicit universal debt constant. -/
theorem complete_norm_to_score (X2 Y2 h d M P S : ℝ) (hX : 0<X2) (hY : 0<Y2)
    (hh : 4 ≤ h) (hd : 0 ≤ d) (hsmall : d ≤ h/4) (hM : 0<M) (hMP : M ≤ P)
    (hnorm : 2*Real.log ((h-1-d)/M)+S ≤ Real.log (Y2/X2)) :
    S-8*d/h ≤ Real.log ((Y2/X2)*(P/(h-2))^2) := by
  have hP : 0<P := hM.trans_le hMP
  have hr : 0<h-2 := by linarith
  have hcorr := exterior_log_correction h d M P hh hd hsmall hM hMP
  rw [neg_mul,neg_div] at hcorr
  rw [Real.log_mul (div_pos hY hX).ne' (sq_pos_of_pos (div_pos hP hr)).ne',Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [hcorr,hnorm]

end
end SilverAudit.Tiles
