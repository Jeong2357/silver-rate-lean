-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ArcBarrierActive

namespace SilverAudit.Arc
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 800000

theorem continuous_perpendicular : Continuous perpendicular := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact Real.continuous_sin.neg
  · exact Real.continuous_cos

/-- The barrier inequalities admit a point strict in every direction, including
both coordinate constraints. -/
theorem barrier_strict_point (ε : ℝ) (hε : 0 < ε) (J : ℝ → ℝ) (hc : ContinuousAt J 0)
    (hJ : 0 < J 0) (hJn : ∀ t ∈ Icc 0 (terminalAngle ε), 0 ≤ J t) :
    ∃ S : Plane, 0 < S 0 ∧ 0 < S 1 ∧
      ∀ t ∈ Icc 0 (terminalAngle ε), inner ℝ (perpendicular t) S < J t := by
  let W := J 0/2
  have hW : 0 < W := by dsimp [W]; positivity
  have hev : ∀ᶠ t in nhds (0 : ℝ), W < J t :=
    hc.eventually (isOpen_Ioi.mem_nhds (by dsimp [W]; linarith : W < J 0))
  obtain ⟨r,hr,hrange⟩ := Metric.eventually_nhds_iff.mp hev
  let δ := min (r/2) (terminalAngle ε/2)
  have hδ : 0 < δ := lt_min (by positivity) (by have := (terminalAngle_bounds ε hε).1; positivity)
  have hδΘ : δ ≤ terminalAngle ε := (min_le_right _ _).trans (by have := (terminalAngle_bounds ε hε).1; linarith)
  have hδr : δ < r := (min_le_left _ _).trans_lt (by linarith)
  have hδπ : δ < Real.pi/2 := hδΘ.trans_lt (terminalAngle_bounds ε hε).2
  have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  let X := W/Real.sin δ+1
  have hX : 0 < X := by dsimp [X]; positivity
  refine ⟨vec X W,hX,hW,fun t ht => ?_⟩
  rw [perpendicular,vec_inner]
  have hst : 0 ≤ Real.sin t := (trig_sector ε t hε ht).1
  have hct : Real.cos t ≤ 1 := Real.cos_le_one t
  by_cases htd : t < δ
  · have hjt : W < J t := hrange (by rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]; exact htd.trans hδr)
    have hxneg := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hst) hX.le
    have hwle := mul_le_mul_of_nonneg_right hct hW.le
    nlinarith
  · have hs : Real.sin δ ≤ Real.sin t := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (ht.2.trans (terminalAngle_bounds ε hε).2.le) (le_of_not_gt htd)
    have he : Real.sin δ*X=W+Real.sin δ := by dsimp [X]; field_simp
    have hm := mul_le_mul_of_nonneg_right hs hX.le
    have hwle := mul_le_mul_of_nonneg_right hct hW.le
    have hjn := hJn t ht
    nlinarith

theorem Profile.domain_strict_point {ε : ℝ} (hε : 0 < ε) (P : Profile (terminalAngle ε))
    (hk : Continuous P.k) (hr : Continuous P.r) (hkp : ∀ t, 0 < P.k t) :
    ∃ S : Plane, 0 < S 0 ∧ 0 < S 1 ∧
      ∀ t ∈ Icc 0 (terminalAngle ε), inner ℝ (perpendicular t) S < P.barrier t := by
  have hc : ContinuousAt P.barrier 0 := (domainIntegral_derivative P.k P.r hk hr hkp _ 0).continuousAt
  have hj : 0 < P.barrier 0 := domainIntegral_positive P.k P.r hk hr hkp _ _
    (terminalAngle_bounds ε hε).1 P.radius_positive
  exact barrier_strict_point ε hε P.barrier hc hj P.barrier_nonnegative

end
end SilverAudit.Arc
