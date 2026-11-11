-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CorrectedGainFinite

namespace SilverAudit.Bands
open Silver
noncomputable section
set_option maxHeartbeats 3400000

theorem log_shift_bound (t B x s : ℝ) (ht : 0<t) (hB : 0 ≤ B) (hx : t/2 ≤ x)
    (hBsmall : B ≤ t/4) (hs : |s| ≤ B) :
    0<x+s ∧ |Real.log ((x+s)/x)| ≤ 4*B/t := by
  have hx0 : 0<x := by linarith
  have hslo := (abs_le.mp hs).1
  have hhalf : x/2 ≤ x+s := by linarith
  have hpos : 0<x+s := by linarith
  have hlog := Calculus.log_ratio_bound (x+s) x hx0 hhalf
  have heq : |x+s-x|=|s| := by congr 1; ring
  rw [heq] at hlog
  refine ⟨hpos,?_⟩
  calc
    _ ≤ (2/x)*B := hlog.trans (mul_le_mul_of_nonneg_left hs (by positivity))
    _ = 2*(B/x) := by ring
    _ ≤ 2*(B/(t/2)) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hB (by linarith : 0<t/2) hx) (by norm_num)
    _ = _ := by field_simp <;> ring

theorem gain_difference_formula (a b t z A B T Z : ℝ)
    (ha : 0<a) (hb : 0<b) (ht : 0<t) (hz : 0<z)
    (hA : 0<A) (hB : 0<B) (hT : 0<T) (hZ : 0<Z) :
    gain A B T Z-gain a b t z=
      Real.log (T/t)+Real.log (Z/z)-Real.log (A/a)-Real.log (B/b) := by
  rw [gain,gain,Real.log_div (mul_pos hT hZ).ne' (mul_pos hA hB).ne',Real.log_mul hT.ne' hZ.ne',Real.log_mul hA.ne' hB.ne',
    Real.log_div (mul_pos ht hz).ne' (mul_pos ha hb).ne',Real.log_mul ht.ne' hz.ne',Real.log_mul ha.ne' hb.ne',
    Real.log_div hT.ne' ht.ne',Real.log_div hZ.ne' hz.ne',Real.log_div hA.ne' ha.ne',Real.log_div hB.ne' hb.ne']
  ring

/-- Simultaneously shift the corrected pivot upward and all three masses
downward. The literal gain changes by at most a universal relative pad error. -/
theorem gain_padding_shift (t B a b v z s : ℝ) (ht : 0<t) (hB : 0 ≤ B) (hBsmall : B ≤ t/4)
    (ha : t/2 ≤ a) (hb : t/2 ≤ b) (hv : t/2 ≤ v) (hz : t/2 ≤ z) (hs : |s| ≤ B) :
    |gain (a-s) (b-s) (v+s) (z-s)-gain a b v z| ≤ 16*B/t := by
  have hneg : |-s| ≤ B := by simpa only [abs_neg] using hs
  have hA := log_shift_bound t B a (-s) ht hB ha hBsmall hneg
  have hBb := log_shift_bound t B b (-s) ht hB hb hBsmall hneg
  have hV := log_shift_bound t B v s ht hB hv hBsmall hs
  have hZ := log_shift_bound t B z (-s) ht hB hz hBsmall hneg
  rw [gain_difference_formula a b v z (a-s) (b-s) (v+s) (z-s)
    (by linarith) (by linarith) (by linarith) (by linarith) hA.1 hBb.1 hV.1 hZ.1]
  have h1 := abs_add_le (Real.log ((v+s)/v)) (Real.log ((z-s)/z))
  have h2 := abs_add_le (Real.log ((v+s)/v)+Real.log ((z-s)/z)) (-Real.log ((a-s)/a))
  have h3 := abs_add_le (Real.log ((v+s)/v)+Real.log ((z-s)/z)-Real.log ((a-s)/a)) (-Real.log ((b-s)/b))
  simp only [abs_neg,← sub_eq_add_neg] at h2 h3 hA hBb hZ
  rw [show 16*B/t=4*(4*B/t) by ring]
  linarith only [h1,h2,h3,hA.2,hBb.2,hV.2,hZ.2]

end
end SilverAudit.Bands
