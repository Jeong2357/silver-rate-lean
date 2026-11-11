-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CutMassUpdate

namespace SilverAudit.Capacity
noncomputable section
set_option maxHeartbeats 1400000

/-- A decrease of the product of two selected excesses raises the cut cost. -/
theorem cutCost_pair_decrease (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool)
    (i j : Fin n) (q r acc Λ : ℝ) (hij : i ≠ j)
    (hh : ∀ k, 0 ≤ h k) (hacc : 0 ≤ acc) (hΛ : 0 ≤ Λ)
    (he : Eligible n h mask) (hi : mask i=true) (hj : mask j=true)
    (hq : 2 < q) (hr : 2 < r) (hp : (q-2)*(r-2) < (h i-2)*(h j-2)) :
    cutCost n h mask acc Λ <
      cutCost n (Function.update (Function.update h i q) j r) mask acc Λ := by
  have he1 := eligible_update n h mask i q he hq
  have he2 := eligible_update n (Function.update h i q) mask j r he1 hr
  have hh1 := nonnegative_update n h i q hh (by linarith)
  have hh2 := nonnegative_update n (Function.update h i q) j r hh1 (by linarith)
  have hpos := realCutCost_positive n h mask acc Λ hh hacc hΛ he
  have hpden : 0 < (q-2)*(r-2) := mul_pos (by linarith) (by linarith)
  have hfactor : 1 < ((h i-2)*(h j-2))/((q-2)*(r-2)) :=
    (lt_div_iff₀ hpden).mpr (by simpa using hp)
  rw [cutCost_eq_ofReal n h mask acc Λ hh hacc hΛ he,
    cutCost_eq_ofReal n _ mask acc Λ hh2 hacc hΛ he2,
    realCutCost_update_selected n (Function.update h i q) mask j r acc Λ hj he1,
    realCutCost_update_selected n h mask i q acc Λ hi he,
    Function.update_of_ne hij.symm]
  have hincr := mul_lt_mul_of_pos_left hfactor hpos
  have heq : realCutCost n h mask acc Λ * ((h i-2)*(h j-2)/((q-2)*(r-2)))=
      realCutCost n h mask acc Λ*(h i-2)/(q-2)*(h j-2)/(r-2) := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [heq] at hincr
  simp only [mul_one] at hincr
  exact (ENNReal.ofReal_lt_ofReal_iff (hpos.trans hincr)).mpr hincr

/-- One uniform perturbation works for both equal and unequal ordered excesses. -/
theorem ordered_pair_product_decreases (u v t : ℝ) (hu : 0 < u) (huv : u ≤ v) (ht : 0 < t) :
    (u-t)*(v+t+t^2/(2*u)) < u*v := by
  have hd : 0 < t^2/(2*u) := div_pos (sq_pos_of_pos ht) (by linarith)
  have hc : u*(t^2/(2*u))=t^2/2 := by field_simp <;> ring
  have hneg := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr huv) ht.le
  have hmul := mul_nonneg ht.le hd.le
  nlinarith [sq_pos_of_pos ht]

end
end SilverAudit.Capacity
