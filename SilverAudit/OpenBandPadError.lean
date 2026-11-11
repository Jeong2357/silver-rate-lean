-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.OpenBandTelescoping

namespace SilverAudit.Bands
open Set
noncomputable section
set_option maxHeartbeats 3400000

theorem threshold_pad_count_error (K : ℕ) (L u c1 W : ℝ)
    (hcount : (K : ℝ)*(Real.exp L)^Silver.nu ≤ W) (hW : 0 ≤ W) (hL : u/2 ≤ L) :
    (K : ℝ)*(Real.exp (c1*u))^Silver.nu ≤ W*Real.exp (-(Silver.nu*(1/2-c1))*u) := by
  have hid : (Real.exp L)^Silver.nu*Real.exp (Silver.nu*(c1*u-L))=(Real.exp (c1*u))^Silver.nu := by
    rw [← Real.exp_mul,← Real.exp_mul,← Real.exp_add]
    congr 1
    ring
  calc
    _ = ((K : ℝ)*(Real.exp L)^Silver.nu)*Real.exp (Silver.nu*(c1*u-L)) := by rw [mul_assoc,hid]
    _ ≤ W*Real.exp (Silver.nu*(c1*u-L)) := mul_le_mul_of_nonneg_right hcount (Real.exp_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [Silver.nu_positive])) hW

/-- The error for an actual Cartesian band is bounded by three pad errors
per vertex, and the actual lower-cut rank count pays for all those vertices. -/
theorem ScheduleTree.openBand_pad_error (T : ScheduleTree) (hT : T.Cartesian) (L H u c1 Λ W : ℝ)
    (hB : 1 ≤ Real.exp (c1*u)) (hΛ : 0 ≤ Λ) (hW : 0 ≤ W) (hL : u/2 ≤ L)
    (hcount : ((strictRankCount T.schedule.length (fun j => T.schedule[j.val]) (Real.exp L)) : ℝ)*
      (Real.exp L)^Silver.nu ≤ W) :
    |(∑ p ∈ T.vertexOpenBand L H,T.splitDrop p (Real.exp (c1*u)) Λ)-
      ∑ p ∈ T.vertexOpenBand L H,T.splitDrop p 1 Λ| ≤
      3*W*Real.exp (-(Silver.nu*(1/2-c1))*u) := by
  classical
  let S := T.vertexOpenBand L H
  have hcard := T.openBand_card_count hT L H
  have hcardR : (S.card : ℝ) ≤ strictRankCount T.schedule.length (fun j => T.schedule[j.val]) (Real.exp L) := by
    exact_mod_cast hcard
  have hcountpad := threshold_pad_count_error _ L u c1 W hcount hW hL
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ S,|T.splitDrop p (Real.exp (c1*u)) Λ-T.splitDrop p 1 Λ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ S,3*(Real.exp (c1*u))^Silver.nu :=
      Finset.sum_le_sum (fun p _ => T.splitDrop_pad_variation p _ Λ hB hΛ)
    _ = (S.card : ℝ)*(3*(Real.exp (c1*u))^Silver.nu) := by simp
    _ ≤ (strictRankCount T.schedule.length (fun j => T.schedule[j.val]) (Real.exp L) : ℝ)*
        (3*(Real.exp (c1*u))^Silver.nu) := mul_le_mul_of_nonneg_right hcardR (by positivity)
    _ ≤ _ := by nlinarith only [hcountpad]

theorem sum_fin_adjacent (m : ℕ) (f : Fin (m+1) → ℝ) :
    (∑ i : Fin m,(f i.castSucc-f i.succ))=f 0-f (Fin.last m) := by
  have h0 := Fin.sum_univ_succ f
  have hl := Fin.sum_univ_castSucc f
  rw [Finset.sum_sub_distrib]
  linarith

/-- Exact band telescoping with a quantitative total error for the actual
per-band pads; the error depends only on the smallest dyadic scale. -/
theorem ScheduleTree.dyadic_power_decrease (T : ScheduleTree) (hT : T.Cartesian)
    (U Y c1 Λ W : ℝ) (m : ℕ) (x : Fin (m+1) → ℝ)
    (hU : 0<U) (hY : 0<Y) (hYm : Y ≤ dyadicScale U m) (hc1 : c1<1/2)
    (hΛ : 0 ≤ Λ) (hW : 0 ≤ W)
    (hx : ∀ i : Fin m,x i.succ ≤ x i.castSucc)
    (hB : ∀ i : Fin m,1 ≤ Real.exp (c1*dyadicScale U i.val))
    (hBL : ∀ i : Fin m,Real.exp (c1*dyadicScale U i.val)<Real.exp (x i.succ))
    (hlower : ∀ i : Fin m,dyadicScale U i.val/2 ≤ x i.succ)
    (hcount : ∀ i : Fin m,
      (strictRankCount T.schedule.length (fun j => T.schedule[j.val]) (Real.exp (x i.succ)) : ℝ)*
        (Real.exp (x i.succ))^Silver.nu ≤ W) :
    thresholdPotential T.schedule (x 0) 1 Λ-thresholdPotential T.schedule (x (Fin.last m)) 1 Λ-
      3*W*(Real.exp (-(Silver.nu*(1/2-c1))*Y)/(1-Real.exp (-(Silver.nu*(1/2-c1))*Y))) ≤
      ∑ i : Fin m,∑ p ∈ T.vertexOpenBand (x i.succ) (x i.castSucc),
        T.splitDrop p (Real.exp (c1*dyadicScale U i.val)) Λ := by
  let a := Silver.nu*(1/2-c1)
  have ha : 0<a := mul_pos Silver.nu_positive (by linarith)
  have hper : ∀ i : Fin m,
      thresholdPotential T.schedule (x i.castSucc) 1 Λ-thresholdPotential T.schedule (x i.succ) 1 Λ-
        3*W*Real.exp (-a*dyadicScale U i.val) ≤
      ∑ p ∈ T.vertexOpenBand (x i.succ) (x i.castSucc),T.splitDrop p (Real.exp (c1*dyadicScale U i.val)) Λ := by
    intro i
    have he := T.openBand_pad_error hT (x i.succ) (x i.castSucc) (dyadicScale U i.val) c1 Λ W
      (hB i) hΛ hW (hlower i) (hcount i)
    rw [T.openBand_drop hT _ _ 1 Λ (hx i) (by norm_num) (lt_of_le_of_lt (hB i) (hBL i))] at he
    have hh := (abs_le.mp he).1
    dsimp only [a]
    linarith only [hh]
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin m) _ => hper i)
  rw [Finset.sum_sub_distrib,sum_fin_adjacent m (fun i => thresholdPotential T.schedule (x i) 1 Λ)] at hsum
  have hexp := dyadic_exp_sum_bottom_bound U Y a m hU hY ha hYm
  have hfin : (∑ i : Fin m,Real.exp (-a*dyadicScale U i.val))=
      ∑ i ∈ Finset.range m,Real.exp (-a*dyadicScale U i) :=
    Fin.sum_univ_eq_sum_range (fun i => Real.exp (-a*dyadicScale U i)) m
  have hscaled := mul_le_mul_of_nonneg_left hexp (mul_nonneg (by norm_num : (0:ℝ)≤3) hW)
  rw [← hfin,Finset.mul_sum] at hscaled
  dsimp only [a] at hsum hscaled
  linarith only [hsum,hscaled]

end
end SilverAudit.Bands
