-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TileShapeBounds

namespace SilverAudit.Tiles
open Silver Bands
noncomputable section
set_option maxHeartbeats 5200000

/-- Three independent actual shape ratios have a common nonzero beta
coefficient; its upper error is independent of pruning depth. -/
theorem beta_shape_coefficient (ζ x y z : ℝ) (hζ : 0<ζ)
    (hxl : phaseReference/2 ≤ x) (hxu : x ≤ phaseReference*(1+ζ))
    (hyl : sourceReference/2 ≤ y) (hyu : y ≤ sourceReference*(1+ζ))
    (hzl : pivotReference/(1+ζ) ≤ z) (hzu : z ≤ 2*pivotReference) :
    1/8 ≤ x*y/z ∧ x*y/z ≤ (1+ζ)^3 := by
  obtain ⟨hp,hs,hk⟩ := shape_reference_positive
  have hζ1 : 0<1+ζ := by linarith
  have hx : 0<x := lt_of_lt_of_le (by linarith) hxl
  have hy : 0<y := lt_of_lt_of_le (by linarith) hyl
  have hz : 0<z := (div_pos hk hζ1).trans_le hzl
  have hproduct : phaseReference*sourceReference=pivotReference :=
    (div_eq_one_iff_eq hk.ne').mp shape_reference_product
  have hnuml := mul_le_mul hxl hyl (show 0 ≤ sourceReference/2 by linarith) hx.le
  have hnumu := mul_le_mul hxu hyu hy.le (mul_pos hp hζ1).le
  constructor
  · calc
      (1:ℝ)/8 = (phaseReference/2)*(sourceReference/2)/(2*pivotReference) := by
        have heq : (phaseReference/2)*(sourceReference/2)/(2*pivotReference)=
            (phaseReference*sourceReference)/(8*pivotReference) := by ring
        rw [heq,hproduct]
        field_simp
      _ ≤ x*y/(2*pivotReference) := div_le_div_of_nonneg_right hnuml (by linarith)
      _ ≤ x*y/z := div_le_div_of_nonneg_left (mul_pos hx hy).le hz hzu
  · calc
      _ ≤ (phaseReference*(1+ζ)*(sourceReference*(1+ζ)))/z := div_le_div_of_nonneg_right hnumu hz.le
      _ ≤ (phaseReference*(1+ζ)*(sourceReference*(1+ζ)))/(pivotReference/(1+ζ)) :=
        div_le_div_of_nonneg_left (by positivity) (div_pos hk hζ1) hzl
      _ = (1+ζ)^3 := by
        have heq : phaseReference*(1+ζ)*(sourceReference*(1+ζ))=
            (phaseReference*sourceReference)*(1+ζ)^2 := by ring
        rw [heq,hproduct]
        field_simp
        <;> ring

theorem beta_interior_identity (T : ScheduleTree) (current next ancestor : List Bool)
    (hK : T.virtualPivot ancestor ≠ 0) :
    tileBeta T current (T.virtualPivot ancestor) (tileSourceHeight T next)=
      (tilePhaseRatio T current*(tileSourceHeight T next/T.intervalMass next)/
        (T.virtualPivot ancestor/T.intervalMass ancestor))*(T.intervalMass next/T.intervalMass ancestor) := by
  rw [tileBeta_phase]
  have hm := (Shallow.intervalMass_positive T next).ne'
  have ha := (Shallow.intervalMass_positive T ancestor).ne'
  field_simp
  <;> ring

/-- A single uniform local tolerance suffices for the sharp interior beta
upper bound, at every nonzero ancestor distance. -/
theorem beta_margin (ε : ℝ) (hε : 0<ε) : ∃ ζ : ℝ,0<ζ ∧ ζ ≤ 1 ∧ rho⁻¹+ζ<1 ∧
    (1+ζ)^3*(rho⁻¹+ζ) ≤ rho⁻¹+ε := by
  let q := rho⁻¹
  have hq : 0<q := inv_pos.mpr rho_positive
  have hq1 : q<1 := (inv_lt_one₀ rho_positive).mpr (by linarith [rho_bounds.1])
  let ζ := min ((1-q)/2) (min 1 (ε/16))
  have hζ : 0<ζ := lt_min (by linarith) (lt_min (by norm_num) (by positivity))
  have hζq : ζ ≤ (1-q)/2 := min_le_left _ _
  have hζ1 : ζ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hζε : ζ ≤ ε/16 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ζ,hζ,hζ1,by linarith,?_⟩
  have hsq : ζ^2 ≤ ζ := by nlinarith only [mul_nonneg hζ.le (sub_nonneg.mpr hζ1)]
  have hcube : ζ^3 ≤ ζ := by
    have hm := mul_le_mul_of_nonneg_right hsq hζ.le
    nlinarith only [hm,hsq]
  have hpow : (1+ζ)^3 ≤ 1+7*ζ := by nlinarith only [hsq,hcube]
  have hm := mul_le_mul_of_nonneg_right hpow (add_nonneg hq.le hζ.le)
  have hqζ := mul_le_mul_of_nonneg_right hq1.le hζ.le
  change (1+ζ)^3*(q+ζ) ≤ q+ε
  nlinarith only [hm,hqζ,hsq,hζε]

end
end SilverAudit.Tiles
