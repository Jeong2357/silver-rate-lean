-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.BandErrorAsymptotics

namespace SilverAudit.Transport
open Bands Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem inverse_cube_step (s x : ℝ) (hs : 0<s) (hx : s<x) :
    1/x^3 ≤ (1/(2*s))*(1/(x-s)^2-1/x^2) := by
  have hx0 : 0<x := hs.trans hx
  have hxs : 0<x-s := sub_pos.mpr hx
  have hid : (1/(2*s))*(1/(x-s)^2-1/x^2)-1/x^3 =
      s*(3*x-2*s)/(2*x^3*(x-s)^2) := by
    field_simp [hs.ne',hx0.ne',hxs.ne'] <;> ring
  have hnon : 0 ≤ s*(3*x-2*s)/(2*x^3*(x-s)^2) := by
    apply div_nonneg
    · exact mul_nonneg hs.le (by linarith)
    · positivity
  linarith only [hid,hnon]

theorem log_dyadic_succ (U : ℝ) (hU : 0<U) (i : ℕ) :
    Real.log (dyadicScale U (i+1))=Real.log (dyadicScale U i)-Real.log 2 := by
  rw [dyadicScale_succ,Real.log_div (dyadicScale_positive U hU i).ne' (by norm_num)]

theorem dyadic_log_cube_sum (U Y : ℝ) (m : ℕ) (hU : 0<U)
    (hY : 1<Y) (hYm : Y ≤ dyadicScale U m) :
    (∑ i : Fin m,1/(Real.log (dyadicScale U i.val))^3) ≤
      1/(2*Real.log 2)*(1/(Real.log Y)^2) := by
  let t := fun i => Real.log (dyadicScale U i)
  let g := fun i => 1/(t i)^2
  have hs : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hYlog : 0<Real.log Y := Real.log_pos hY
  have ht (i : ℕ) (hi : i ≤ m) : Real.log Y ≤ t i :=
    Real.log_le_log (by linarith only [hY])
      (hYm.trans (dyadicScale_antitone U hU.le hi))
  have hpoint (i : ℕ) (hi : i ∈ Finset.range m) :
      1/(t i)^3 ≤ (1/(2*Real.log 2))*(g (i+1)-g i) := by
    have hi' : i+1 ≤ m := by have := Finset.mem_range.mp hi; omega
    have hnext : 0<t (i+1) := hYlog.trans_le (ht (i+1) hi')
    have hrel : t (i+1)=t i-Real.log 2 := log_dyadic_succ U hU i
    have h := inverse_cube_step (Real.log 2) (t i) hs (by linarith only [hnext,hrel])
    simpa only [g,← hrel] using h
  have hsum := Finset.sum_le_sum hpoint
  rw [← Finset.mul_sum] at hsum
  have htel (n : ℕ) : (∑ i ∈ Finset.range n,(g (i+1)-g i))=g n-g 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih]; ring
  rw [htel] at hsum
  have hm : 1/(t m)^2 ≤ 1/(Real.log Y)^2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith only [ht m le_rfl,hYlog]
  have hg0 : 0 ≤ g 0 := by dsimp only [g]; positivity
  rw [Fin.sum_univ_eq_sum_range (fun i => 1/(Real.log (dyadicScale U i))^3)]
  change (∑ i ∈ Finset.range m,1/(t i)^3) ≤ _
  exact hsum.trans (mul_le_mul_of_nonneg_left (by change g m-g 0 ≤ _; dsimp only [g] at *; linarith only [hm,hg0]) (by positivity))

def dyadicLogTail (Y : ℝ) : ℝ := 2/(Real.log 2*(Real.log Y)^2)

theorem dyadicLogTail_zero : Tendsto dyadicLogTail atTop (nhds 0) := by
  have hi : Tendsto (fun Y : ℝ => (Real.log Y)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hEq : dyadicLogTail=(fun Y : ℝ => (2/Real.log 2)*((Real.log Y)⁻¹)^2) := by
    funext Y
    dsimp only [dyadicLogTail]
    ring
  rw [hEq]
  simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero] using (hi.pow 2).const_mul (2/Real.log 2)

theorem dyadic_band_error_tail (a c0 c : ℝ) (ha : 0<a) (hc0 : 0<c0) (hc : 0<c) :
    ∀ᶠ Y : ℝ in atTop,∀ (U : ℝ) (m : ℕ),0<U → Y ≤ dyadicScale U m →
      (∑ i : Fin m,bandFinalError a c0 c (dyadicScale U i.val)) ≤ dyadicLogTail Y := by
  obtain ⟨u0,hu0⟩ := eventually_atTop.mp (band_error_log_cube a c0 c ha hc0 hc)
  filter_upwards [eventually_ge_atTop (max u0 (2:ℝ))] with Y hY
  intro U m hU hYm
  have hY0 : 1<Y := by have := (max_le_iff.mp hY).2; linarith
  have hbound (i : Fin m) := (hu0 (dyadicScale U i.val)
    ((max_le_iff.mp hY).1.trans (hYm.trans (dyadicScale_antitone U hU.le (by omega))))).2
  have hsum := Finset.sum_le_sum (fun (i : Fin m) (_ : i ∈ Finset.univ) => hbound i)
  simp_rw [show ∀ x : ℝ,4/x=4*(1/x) by intro x; ring] at hsum
  rw [← Finset.mul_sum] at hsum
  have hlog := mul_le_mul_of_nonneg_left (dyadic_log_cube_sum U Y m hU hY0 hYm) (by norm_num : (0:ℝ) ≤ 4)
  have hid : 4*(1/(2*Real.log 2)*(1/(Real.log Y)^2))=dyadicLogTail Y := by
    dsimp only [dyadicLogTail]
    ring
  rw [hid] at hlog
  exact hsum.trans hlog

end
end SilverAudit.Transport
