-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TileDepthNegativeBudget

namespace SilverAudit.Tiles
open Silver Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 5200000

def boundaryProfile (t : ℝ) : ℝ := phaseReference*(1+t)*(sourceReference+t)*(rho+t)/(1-2*t)

theorem phase_source_rho : phaseReference*sourceReference*rho=rho⁻¹ := by
  have hk := shape_reference_positive.2.2
  have heq := (div_eq_one_iff_eq hk.ne').mp shape_reference_product
  rw [heq,pivotReference]
  field_simp [rho_positive.ne']

theorem boundaryProfile_continuousAt : ContinuousAt boundaryProfile 0 := by
  have hn : Continuous (fun t : ℝ => phaseReference*(1+t)*(sourceReference+t)*(rho+t)) := by fun_prop
  have hd : Continuous (fun t : ℝ => 1-2*t) := by fun_prop
  exact hn.continuousAt.div hd.continuousAt (by norm_num)

theorem boundary_margin (ε : ℝ) (hε : 0<ε) : ∃ t : ℝ,0<t ∧ t ≤ 1/4 ∧ boundaryProfile t ≤ HighParameters.rq+ε := by
  have hzero : boundaryProfile 0=rho⁻¹ := by
    simpa only [boundaryProfile,add_zero,mul_one,mul_zero,sub_zero,div_one] using phase_source_rho
  have hev := boundaryProfile_continuousAt.tendsto.eventually
    (gt_mem_nhds (show boundaryProfile 0 < rho⁻¹+ε by rw [hzero]; linarith))
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hev
  let t := min (r/2) (1/4)
  have ht : 0<t := lt_min (by positivity) (by norm_num)
  have htr : t<r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hh := hball (show dist t 0<r by rw [Real.dist_eq,sub_zero,abs_of_pos ht]; exact htr)
  refine ⟨t,ht,min_le_right _ _,?_⟩
  rw [rq_eq_inverse_rho]
  exact hh.le

theorem exterior_boundary_upper (t H Mr hp debt : ℝ) (ht : 0<t) (htsmall : t ≤ 1/4)
    (hH : 0<H) (hMr : 0<Mr) (hhp : 0<hp) (hKe : 0<hp-1-debt)
    (hsource : H/Mr ≤ sourceReference+t) (hmass : Mr/hp ≤ rho+t)
    (hdebt : (1+debt)/hp ≤ 2*t) :
    phaseReference*(1+t)*(H/(hp-1-debt)) ≤ boundaryProfile t := by
  have hden : 0<1-2*t := by linarith
  have hratio : 1-2*t ≤ (hp-1-debt)/hp := by
    have heq : (hp-1-debt)/hp=1-(1+debt)/hp := by field_simp <;> ring
    rw [heq]
    linarith only [hdebt]
  have hs := shape_reference_positive.2.1
  have hn := mul_le_mul hsource hmass (div_pos hMr hhp).le (by linarith : 0 ≤ sourceReference+t)
  have hquot : ((H/Mr)*(Mr/hp))/((hp-1-debt)/hp) ≤ ((sourceReference+t)*(rho+t))/(1-2*t) := by
    calc
      _ ≤ ((sourceReference+t)*(rho+t))/((hp-1-debt)/hp) := div_le_div_of_nonneg_right hn (div_pos hKe hhp).le
      _ ≤ _ := div_le_div_of_nonneg_left (by nlinarith [rho_positive]) hden hratio
  have heq : ((H/Mr)*(Mr/hp))/((hp-1-debt)/hp)=H/(hp-1-debt) := by field_simp <;> ring
  rw [heq] at hquot
  have hm := mul_le_mul_of_nonneg_left hquot
    (mul_pos shape_reference_positive.1 (show 0<1+t by linarith)).le
  have hrhs : phaseReference*(1+t)*((sourceReference+t)*(rho+t)/(1-2*t))=
      phaseReference*(1+t)*(sourceReference+t)*(rho+t)/(1-2*t) := by ring
  rw [hrhs] at hm
  exact hm

theorem exterior_boundary_lower (u γ H hv hp debt c C : ℝ) (hu : 0<u) (hc : 0<c) (hC : 0<C)
    (hhv : 0<hv) (hdebt : 0 ≤ debt) (hKe : 0<hp-1-debt)
    (hsource : c*hv ≤ H) (htarget : hp ≤ C*u^γ*hv) :
    (c/C)*u^(-γ) ≤ H/(hp-1-debt) := by
  have hH : 0<H := (mul_pos hc hhv).trans_le hsource
  have hhp : 0<hp := by linarith
  have hden : 0<C*u^γ*hv := mul_pos (mul_pos hC (Real.rpow_pos_of_pos hu _)) hhv
  calc
    (c/C)*u^(-γ)=(c*hv)/(C*u^γ*hv) := by
      rw [Real.rpow_neg hu.le]
      field_simp [hC.ne',hhv.ne',(Real.rpow_pos_of_pos hu γ).ne']
    _ ≤ H/(C*u^γ*hv) := div_le_div_of_nonneg_right hsource hden.le
    _ ≤ H/hp := div_le_div_of_nonneg_left hH.le hhp htarget
    _ ≤ H/(hp-1-debt) := div_le_div_of_nonneg_left hH.le hKe (by linarith)

end
end SilverAudit.Tiles
