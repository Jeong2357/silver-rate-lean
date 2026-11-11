-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.InverseMerge

namespace SilverAudit.Capacity
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1600000

/-- Bounded child costs force a bounded parent through the actual inverse. -/
theorem inverse_merge_bounded (A x y J : ℝ) (hA : 0 ≤ A)
    (hx : ArcCost.phi 0 ≤ x) (hy : ArcCost.phi 0 ≤ y) (hxA : x ≤ A) (hyA : y ≤ A) (hxJ : x < J)
    (heq : ArcCost.inversePhi J=ArcCost.inversePhi x+ArcCost.inversePhi y+2+x*y/J) :
    J ≤ ArcCost.phi (3*A+2) := by
  have hφ := ArcCost.phi_positive 0 (by norm_num)
  have hx0 : 0 < x := hφ.trans_le hx
  have hy0 : 0 < y := hφ.trans_le hy
  have hJ0 : 0 < J := hx0.trans hxJ
  have hq : x*y/J ≤ y := (div_le_iff₀ hJ0).mpr (by nlinarith)
  have hex := ArcCost.inverseError_lower x hx
  have hey := ArcCost.inverseError_lower y hy
  unfold ArcCost.inverseError at hex hey
  have hψ : ArcCost.inversePhi J ≤ 3*A+2 := by linarith
  have hmono := ArcCost.phi_strictMono.monotoneOn (ArcCost.inversePhi_nonnegative J)
    (by linarith : 0 ≤ 3*A+2) hψ
  rw [ArcCost.phi_inversePhi J (hx.trans hxJ.le)] at hmono
  exact hmono

/-- A single additive cost makes every actual inverse merge subadditive at
any exponent strictly below nu. All thresholds come from proved limits. -/
theorem exists_merge_cost (a : ℝ) (ha : 0 < a) (haν : a < Silver.nu) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y J : ℝ, ArcCost.phi 0 ≤ x → ArcCost.phi 0 ≤ y → x < J → y < J →
      ArcCost.inversePhi J=ArcCost.inversePhi x+ArcCost.inversePhi y+2+x*y/J →
      J^a+C ≤ (x^a+C)+(y^a+C) := by
  have hgap := Calculus.powerGap_positive a Silver.nu ha haν
  let δ := min (1/2 : ℝ) (Calculus.powerGap a Silver.nu/(4*a))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hgap (by linarith))
  have hsmall : ∀ᶠ x in atTop, ArcCost.errorSlope x < δ :=
    ArcCost.errorSlope_tendsto (Iio_mem_nhds hδ)
  obtain ⟨A0,hA0⟩ := eventually_atTop.mp hsmall
  let A := max (2*ArcCost.phi 0) (max A0 1)
  have hAφ : 2*ArcCost.phi 0 ≤ A := le_max_left _ _
  have hAA0 : A0 ≤ A := (le_max_left A0 1).trans (le_max_right _ _)
  have hA1 : 1 ≤ A := (le_max_right A0 1).trans (le_max_right _ _)
  have hlarge : ∀ x y J : ℝ, A ≤ x → ArcCost.phi 0 ≤ y → y ≤ x → x < J →
      ArcCost.inversePhi J=ArcCost.inversePhi x+ArcCost.inversePhi y+2+x*y/J → J^a ≤ x^a+y^a := by
    intro x y J hx hy hyx hxJ heq
    have hsl := hA0 x (hAA0.trans hx)
    have hsl1 : ArcCost.errorSlope x ≤ 1/2 := hsl.le.trans (min_le_left _ _)
    have hsl2 : 4*a*ArcCost.errorSlope x ≤ Calculus.powerGap a Silver.nu := by
      have h := hsl.le.trans (min_le_right _ _)
      have h' := (le_div_iff₀ (by linarith : 0 < 4*a)).mp h
      nlinarith
    exact inverse_merge_power a x y J ha haν (hAφ.trans hx) hy hyx hxJ hsl1 hsl2 heq
  let C := (ArcCost.phi (3*A+2))^a
  have hC : 0 ≤ C := Real.rpow_nonneg (ArcCost.phi_positive _ (by linarith)).le a
  refine ⟨C,hC,fun x y J hx hy hxJ hyJ heq => ?_⟩
  by_cases hxA : A ≤ x
  · by_cases hyx : y ≤ x
    · have h := hlarge x y J hxA hy hyx hxJ heq
      linarith
    · have hyA : A ≤ y := hxA.trans (le_of_not_ge hyx)
      have heq' : ArcCost.inversePhi J=ArcCost.inversePhi y+ArcCost.inversePhi x+2+y*x/J := by
        simpa only [mul_comm,add_assoc,add_left_comm,add_comm] using heq
      have h := hlarge y x J hyA hx (le_of_not_ge hyx) hyJ heq'
      linarith
  · by_cases hyA : A ≤ y
    · have hxy : x ≤ y := (le_of_not_ge hxA).trans hyA
      have heq' : ArcCost.inversePhi J=ArcCost.inversePhi y+ArcCost.inversePhi x+2+y*x/J := by
        simpa only [mul_comm,add_assoc,add_left_comm,add_comm] using heq
      have h := hlarge y x J hyA hx hxy hyJ heq'
      linarith
    · have hJ := inverse_merge_bounded A x y J (by linarith) hx hy (le_of_not_ge hxA) (le_of_not_ge hyA) hxJ heq
      have hJ0 : 0 < J := (ArcCost.phi_positive 0 (by norm_num)).trans_le (hx.trans hxJ.le)
      have hp := Real.rpow_le_rpow hJ0.le hJ ha.le
      have hxpow := Real.rpow_nonneg ((ArcCost.phi_positive 0 (by norm_num)).le.trans hx) a
      have hypow := Real.rpow_nonneg ((ArcCost.phi_positive 0 (by norm_num)).le.trans hy) a
      dsimp only [C] at hC ⊢
      linarith

end
end SilverAudit.Capacity
