-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CapacityBinary
import SilverAudit.SilverPowerMerge

namespace SilverAudit.Capacity
open Set
noncomputable section
set_option maxHeartbeats 1600000

/-- The actual inverse overhead bounds the excess above the silver merge.
Only a proved secant envelope is used. -/
theorem inverse_merge_estimate (x y J : ℝ) (hx : 2*ArcCost.phi 0 ≤ x)
    (hy : ArcCost.phi 0 ≤ y) (hxJ : x < J) (hη : ArcCost.errorSlope x ≤ 1/2)
    (heq : ArcCost.inversePhi J=ArcCost.inversePhi x+ArcCost.inversePhi y+2+x*y/J) :
    J ≤ x+y+x*y/J+4*ArcCost.errorSlope x*y := by
  have hφ := ArcCost.phi_positive 0 (by norm_num)
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := hφ.trans_le hy
  have hJ0 : 0 < J := hx0.trans hxJ
  have hsec := ArcCost.errorSlope_secant x J hx hxJ
  have hey := ArcCost.inverseError_lower y hy
  have hη0 := ArcCost.errorSlope_nonnegative x hx
  have hid : J=x+y+x*y/J+2-ArcCost.inverseError y+ArcCost.inverseError J-ArcCost.inverseError x := by
    unfold ArcCost.inverseError
    linarith
  have hres : J-x-y-x*y/J ≤ ArcCost.errorSlope x*(J-x) := by linarith
  have hq : x*y/J ≤ y := (div_le_iff₀ hJ0).mpr (by nlinarith)
  have hηmul := mul_le_mul_of_nonneg_right hη (sub_nonneg.mpr hxJ.le)
  have hdelta : J-x ≤ 4*y := by linarith
  have hδmul := mul_le_mul_of_nonneg_left hdelta hη0
  nlinarith

/-- For sufficiently small overhead slope, every inverse merge is subadditive
at any exponent strictly below the silver exponent. -/
theorem inverse_merge_power (a x y J : ℝ) (ha : 0 < a) (haν : a < Silver.nu)
    (hx : 2*ArcCost.phi 0 ≤ x) (hy : ArcCost.phi 0 ≤ y) (hyx : y ≤ x) (hxJ : x < J)
    (hη : ArcCost.errorSlope x ≤ 1/2)
    (hsmall : 4*a*ArcCost.errorSlope x ≤ Calculus.powerGap a Silver.nu)
    (heq : ArcCost.inversePhi J=ArcCost.inversePhi x+ArcCost.inversePhi y+2+x*y/J) :
    J^a ≤ x^a+y^a := by
  have hφ := ArcCost.phi_positive 0 (by norm_num)
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := hφ.trans_le hy
  have ha1 : a < 1 := haν.trans Silver.nu_lt_one
  have hη0 := ArcCost.errorSlope_nonnegative x hx
  let s := min J (x+y+x*y/J)
  have hsx : x ≤ s := le_min hxJ.le (by
    have ht := div_pos (mul_pos hx0 hy0) (hx0.trans hxJ)
    linarith)
  have hsy : y ≤ s := hyx.trans hsx
  have hs0 : 0 < s := hx0.trans_le hsx
  have hsJ : s ≤ J := min_le_left _ _
  have hbound := truncated_merge_bound x y J hx0 hy0 hxJ
  have hgap := Calculus.uniform_power_gap a Silver.nu x y s ha haν hy0 hyx hs0.le hbound
  have hest := inverse_merge_estimate x y J hx hy hxJ hη heq
  have hdiff : J-s ≤ 4*ArcCost.errorSlope x*y := by
    dsimp only [s]
    by_cases hm : J ≤ x+y+x*y/J
    · rw [min_eq_left hm]
      have hm0 := mul_nonneg hη0 hy0.le
      nlinarith
    · rw [min_eq_right (le_of_not_ge hm)]
      linarith
  have hinc := Calculus.rpow_increment_bound a y s (J-s) ha.le ha1.le hy0 hsy (sub_nonneg.mpr hsJ)
  rw [add_sub_cancel] at hinc
  have hmul := mul_le_mul_of_nonneg_left hdiff
    (mul_nonneg ha.le (Real.rpow_nonneg hy0.le (a-1)))
  have hident : a*y^(a-1)*(4*ArcCost.errorSlope x*y)=4*a*ArcCost.errorSlope x*y^a := by
    rw [Real.rpow_sub_one hy0.ne']
    field_simp <;> ring
  rw [hident] at hmul
  have herr := mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hy0.le a)
  nlinarith

end
end SilverAudit.Capacity
