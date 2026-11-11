-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.BandWeights

namespace SilverAudit.Transport
open Bands Set
noncomputable section
set_option maxHeartbeats 9000000

theorem effectiveOpenBand_raw_eq (T : ScheduleTree) (hT : T.Cartesian) (B L H : ℝ)
    (hB : 0 ≤ B) (hLH : L ≤ H) (hBL : B<Real.exp L) :
    T.effectiveOpenBand B (Real.log (Real.exp L-B)) (Real.log (Real.exp H-B))=T.vertexOpenBand L H := by
  classical
  have hBH : B<Real.exp H := hBL.trans_le (Real.exp_le_exp.mpr hLH)
  ext v
  constructor
  · intro hv
    obtain ⟨hband,hlow⟩ := Finset.mem_filter.mp hv
    obtain ⟨hpath,hvB,hlog⟩ := Finset.mem_filter.mp hband
    have hvpos : 0<T.vertexValue v := hB.trans_lt hvB
    have hlo := (Real.log_lt_log_iff (sub_pos.mpr hBL) (sub_pos.mpr hvB)).mp hlow
    have hhi := (Real.log_le_log_iff (sub_pos.mpr hvB) (sub_pos.mpr hBH)).mp hlog.2
    exact Finset.mem_filter.mpr ⟨hpath,
      (Real.lt_log_iff_exp_lt hvpos).mpr (by linarith only [hlo]),
      (Real.log_le_iff_le_exp hvpos).mpr (by linarith only [hhi])⟩
  · intro hv
    obtain ⟨hpath,hlo,hhi⟩ := Finset.mem_filter.mp hv
    have hvpos := (T.vertexValue_positive_iff hT v).mpr hpath
    have hvlo := (Real.lt_log_iff_exp_lt hvpos).mp hlo
    have hvhi := (Real.log_le_iff_le_exp hvpos).mp hhi
    have hvB : B<T.vertexValue v := hBL.trans hvlo
    have hloglo := Real.log_lt_log (sub_pos.mpr hBL) (sub_lt_sub_right hvlo B)
    have hloghi := Real.log_le_log (sub_pos.mpr hvB) (sub_le_sub_right hvhi B)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpath,hvB,hloglo.le,hloghi⟩,hloglo⟩

theorem dyadic_effective_band_bounds (U ξ c1 : ℝ) (m : ℕ) (x : Fin (m+1) → ℝ) (i : Fin m)
    (hξ : 0<ξ) (hc1 : c1<1/16) (hu : 0<dyadicScale U i.val)
    (hloc : ∀ j,x j ∈ Icc (dyadicScale U j.val) ((1+ξ)*dyadicScale U j.val))
    (hdec : ∀ j k : Fin (m+1),j<k → x k<x j) :
    let u := dyadicScale U i.val
    let B := Real.exp (c1*u)
    let l := Real.log (Real.exp (x i.succ)-B)
    let r := Real.log (Real.exp (x i.castSucc)-B)
    B<Real.exp (x i.succ) ∧
      Real.log (Real.exp (u/4)-B) ≤ l ∧ l ≤ r ∧ r ≤ Real.log (Real.exp ((1+2*ξ)*u)-B) := by
  let u := dyadicScale U i.val
  let B := Real.exp (c1*u)
  have hxl : u/2 ≤ x i.succ := by
    simpa only [Fin.val_succ,dyadicScale_succ] using (hloc i.succ).1
  have hxr : x i.castSucc ≤ (1+ξ)*u := (hloc i.castSucc).2
  have hx : x i.succ<x i.castSucc := hdec i.castSucc i.succ (by
    simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ]; omega)
  have hBL : B<Real.exp (u/4) := Real.exp_lt_exp.mpr (by nlinarith)
  have hBxl : B<Real.exp (x i.succ) := hBL.trans_le (Real.exp_le_exp.mpr (by linarith only [hxl,hu]))
  have hBxr : B<Real.exp (x i.castSucc) := hBxl.trans (Real.exp_lt_exp.mpr hx)
  refine ⟨hBxl,?_,?_,?_⟩
  · exact Real.log_le_log (sub_pos.mpr hBL) (sub_le_sub_right (Real.exp_le_exp.mpr (by linarith only [hxl,hu])) B)
  · exact Real.log_le_log (sub_pos.mpr hBxl) (sub_le_sub_right (Real.exp_le_exp.mpr hx.le) B)
  · exact Real.log_le_log (sub_pos.mpr hBxr) (sub_le_sub_right (Real.exp_le_exp.mpr (by nlinarith only [hxr,hξ,hu])) B)

end
end SilverAudit.Transport
