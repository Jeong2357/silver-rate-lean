-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ActualWindowWeights

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 2000000

theorem weighted_gain_abel_upper (w L : ℕ → ℝ) (n : ℕ) (d offset A D : ℝ)
    (hd : 0 ≤ d) (hw : 0 ≤ w n) (hdec : ∀ j < n,w (j+1) ≤ w j)
    (hL : ∀ j : ℕ,1 ≤ j → j ≤ n+1 → -d*((j : ℝ)+offset) ≤ L j)
    (hfirst : w 0*L 0 ≤ A)
    (hdrift : (1+offset)*w 0+(∑ j ∈ Finset.range n,w (j+1)) ≤ D) :
    (∑ j ∈ Finset.range (n+1),w j*(L j-L (j+1))) ≤ A+d*D := by
  have hh := rank_energy_abel_bound (fun _ => 0) L w (fun j => w j*(L j-L (j+1))) 1 d offset n
    (by norm_num) hw hdec hL (by intro j hj; ring)
  simp only [zero_sub,one_mul,sub_zero,zero_add] at hh
  have hm := mul_le_mul_of_nonneg_left hdrift hd
  nlinarith

theorem split_energy_sum (P L w E : ℕ → ℝ) (C : ℝ) (n : ℕ)
    (hstep : ∀ j < n+1,P j-P (j+1)=C*w j*(L j-L (j+1))-E j) :
    (∑ j ∈ Finset.range (n+1),E j)=C*(∑ j ∈ Finset.range (n+1),w j*(L j-L (j+1)))-P 0+P (n+1) := by
  have he := rank_energy_abel_identity P L w E C n hstep
  have hl := weighted_log_differences w L n
  have hc := congrArg (fun x : ℝ => C*x) hl
  nlinarith

/-- Complete finite window budgets from the actual split recurrence and the
pointwise logarithmic and mass bounds. The lower gain bound uses the proved
nonnegativity of excess, rather than assuming absolute gain cancellation. -/
theorem split_window_budget (P L w E : ℕ → ℝ) (n : ℕ) (C d offset A D PW : ℝ)
    (hC : 0 < C) (hd : 0 ≤ d) (hA : 0 ≤ A) (hD : 0 ≤ D) (hPW : 0 ≤ PW)
    (hw : 0 ≤ w n) (hdec : ∀ j < n,w (j+1) ≤ w j)
    (hL : ∀ j : ℕ,1 ≤ j → j ≤ n+1 → -d*((j : ℝ)+offset) ≤ L j)
    (hfirst : w 0*L 0 ≤ A)
    (hdrift : (1+offset)*w 0+(∑ j ∈ Finset.range n,w (j+1)) ≤ D)
    (hstep : ∀ j < n+1,P j-P (j+1)=C*w j*(L j-L (j+1))-E j)
    (hE : ∀ j < n+1,0 ≤ E j) (hP0 : 0 ≤ P 0) (hPend : P (n+1) ≤ PW) :
    (∑ j ∈ Finset.range (n+1),E j) ≤ C*(A+d*D)+PW ∧
    |∑ j ∈ Finset.range (n+1),w j*(L j-L (j+1))| ≤ A+d*D+PW/C := by
  have hg := weighted_gain_abel_upper w L n d offset A D hd hw hdec hL hfirst hdrift
  have he := split_energy_sum P L w E C n hstep
  have hE0 : 0 ≤ ∑ j ∈ Finset.range (n+1),E j := Finset.sum_nonneg (fun j hj => hE j (Finset.mem_range.mp hj))
  have hupper := mul_le_mul_of_nonneg_left hg hC.le
  have hdD := mul_nonneg hd hD
  have hfrac : 0 ≤ PW/C := div_nonneg hPW hC.le
  constructor
  · nlinarith
  · apply abs_le.mpr
    constructor
    · have hlo : -(PW/C) ≤ ∑ j ∈ Finset.range (n+1),w j*(L j-L (j+1)) := by
        apply (neg_le_iff_add_nonneg).mpr
        have hmul : C*((∑ j ∈ Finset.range (n+1),w j*(L j-L (j+1)))+PW/C) ≥ 0 := by
          have hid : C*(PW/C)=PW := by field_simp
          nlinarith
        exact nonneg_of_mul_nonneg_right hmul hC
      linarith
    · linarith

end
end SilverAudit.Bands
