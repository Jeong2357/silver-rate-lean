-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.MaxPlusLemma
import SilverAudit.ConcavePowerGap

namespace SilverAudit.Capacity
noncomputable section
set_option maxHeartbeats 1400000

/-- A nonpositive log gain converts the proved max-plus excess inequality
into a pure power bound. -/
theorem silver_power_bound (x y t z : ℝ) (hx : 0 < x) (hy : 0 < y) (ht : 0 < t)
    (hxz : x ≤ z) (hz : z ≤ x+y+t) (hgain : t*z ≤ x*y) : z^Silver.nu ≤ x^Silver.nu+y^Silver.nu := by
  have hz0 : 0 < z := hx.trans_le hxz
  have hbound := Silver.unitExcess_nonnegative (x/t) (y/t) (z/t) (div_pos hx ht) (div_pos hy ht)
    (div_le_div_of_nonneg_right hxz ht.le) (by
      apply (div_le_iff₀ ht).mpr
      have heq : (x/t+y/t+1)*t=x+y+t := by field_simp <;> ring
      rw [heq]
      exact hz)
  rw [Silver.excess_normalize x y t z hx hy ht hz0] at hbound
  have he : 0 ≤ Silver.excess x y t z := by
    have he' := (le_div_iff₀ (Real.rpow_pos_of_pos ht Silver.nu)).mp hbound
    simpa only [zero_mul] using he'
  have hg : Silver.gain x y t z ≤ 0 := by
    unfold Silver.gain
    apply Real.log_nonpos (div_nonneg (mul_nonneg ht.le hz0.le) (mul_nonneg hx.le hy.le))
    exact (div_le_one (mul_pos hx hy)).mpr hgain
  have hterm := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg Silver.coefficient_positive.le (Real.rpow_nonneg ht.le Silver.nu)) hg
  unfold Silver.excess at he
  linarith

/-- With t=xy/J, truncating J at x+y+t gives the silver power bound. -/
theorem truncated_merge_bound (x y J : ℝ) (hx : 0 < x) (hy : 0 < y) (hxJ : x < J) :
    (min J (x+y+x*y/J))^Silver.nu ≤ x^Silver.nu+y^Silver.nu := by
  have hJ : 0 < J := hx.trans hxJ
  have ht : 0 < x*y/J := div_pos (mul_pos hx hy) hJ
  apply silver_power_bound x y (x*y/J) (min J (x+y+x*y/J)) hx hy ht
  · exact le_min hxJ.le (by linarith)
  · exact min_le_right _ _
  · have hmul := mul_le_mul_of_nonneg_left (min_le_left J (x+y+x*y/J)) ht.le
    have heq : x*y/J*J=x*y := div_mul_cancel₀ _ hJ.ne'
    exact hmul.trans_eq heq

end
end SilverAudit.Capacity
