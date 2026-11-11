-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ThresholdPower

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 2000000

/-- A direct logarithmic product bound for any literal gap/checkpoint data.
The terminal parameter is paid once. -/
theorem linear_gap_log_upper (k : ℕ) (m b : Fin k → ℝ) (s B Λ θ : ℝ)
    (hm : ∀ i, 0 ≤ m i) (hs : 0 ≤ s) (hB : 0 < B) (hθ : 0 < θ)
    (hBθ : B ≤ θ/2) (hb : ∀ i, θ ≤ b i) (hΛ : θ ≤ Λ) :
    Real.log ((s+B+Λ)*(∏ i : Fin k,(m i+B))/(∏ i : Fin k,(b i-B)))-Real.log Λ ≤
      (2*((∑ i : Fin k,m i)+s)+(2*(k : ℝ)+1)*B)/θ := by
  have hΛ0 : 0 < Λ := hθ.trans_le hΛ
  have hmp : ∀ i, 0 < m i+B := fun i => add_pos_of_nonneg_of_pos (hm i) hB
  have hbp : ∀ i, 0 < b i-B := by intro i; linarith [hb i]
  have hprodM : 0 < ∏ i : Fin k,(m i+B) := Finset.prod_pos (fun i _ => hmp i)
  have hprodB : 0 < ∏ i : Fin k,(b i-B) := Finset.prod_pos (fun i _ => hbp i)
  have ht : 0 < s+B+Λ := by linarith
  have hlogi (i : Fin k) : Real.log (m i+B)-Real.log (b i-B) ≤ 2*(m i+B)/θ := by
    have hq : 0 < (m i+B)/(b i-B) := div_pos (hmp i) (hbp i)
    have hl := Real.log_le_sub_one_of_pos hq
    rw [Real.log_div (hmp i).ne' (hbp i).ne'] at hl
    have hden : θ/2 ≤ b i-B := by linarith [hb i]
    have hfrac := div_le_div_of_nonneg_left (hmp i).le (by linarith : 0 < θ/2) hden
    have hid : (m i+B)/(θ/2)=2*(m i+B)/θ := by ring
    rw [hid] at hfrac
    linarith
  have hlogt : Real.log (s+B+Λ)-Real.log Λ ≤ (s+B)/θ := by
    have hq : 0 < (s+B+Λ)/Λ := div_pos ht hΛ0
    have hl := Real.log_le_sub_one_of_pos hq
    rw [Real.log_div ht.ne' hΛ0.ne'] at hl
    have hid : (s+B+Λ)/Λ-1=(s+B)/Λ := by field_simp <;> ring
    rw [hid] at hl
    exact hl.trans (div_le_div_of_nonneg_left (by linarith : 0 ≤ s+B) hθ hΛ)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (f := fun i : Fin k => Real.log (m i+B)-Real.log (b i-B))
    (g := fun i : Fin k => 2*(m i+B)/θ) (fun i _ => hlogi i)
  have hsumEq : (∑ i : Fin k,2*(m i+B)/θ)=(2*(∑ i : Fin k,m i)+2*(k : ℝ)*B)/θ := by
    rw [← Finset.sum_div,← Finset.mul_sum,Finset.sum_add_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [hsumEq,Finset.sum_sub_distrib] at hsum
  rw [Real.log_div (mul_pos ht hprodM).ne' hprodB.ne',Real.log_mul ht.ne' hprodM.ne',
    Real.log_prod (fun i _ => (hmp i).ne'),Real.log_prod (fun i _ => (hbp i).ne')]
  have hid : (2*((∑ i : Fin k,m i)+s)+(2*(k : ℝ)+1)*B)/θ=
      (2*(∑ i : Fin k,m i)+2*(k : ℝ)*B)/θ+(s+B)/θ+s/θ := by ring
  rw [hid]
  have hsθ : 0 ≤ s/θ := div_nonneg hs hθ.le
  linarith

end
end SilverAudit.Bands
