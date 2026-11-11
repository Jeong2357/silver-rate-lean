-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ScoreCoefficientBounds

namespace SilverAudit.Transport
noncomputable section
set_option maxHeartbeats 10000000

theorem coefficient_compensation (A B K W E R G : ℝ) (hA : |A-K*W| ≤ E) (hER : E ≤ B+R) :
    K*W*G-R*|G| ≤ A*G+B*|G| := by
  have hbase := neg_abs_le ((A-K*W)*G)
  rw [abs_mul] at hbase
  have herror := mul_le_mul_of_nonneg_right hA (abs_nonneg G)
  have hpay := mul_le_mul_of_nonneg_right hER (abs_nonneg G)
  nlinarith only [hbase,herror,hpay]

theorem scalar_score_compensation (A B K P w H t rem E cstar G : ℝ)
    (hw : 0 ≤ w) (hH : 0 ≤ H) (ht : 0 ≤ t) (hr : 0 ≤ rem) (hE : 0 ≤ E) (hc : 0 ≤ cstar)
    (hK : K ≤ 24*P) (hP : P ≤ 16*K)
    (hsmall : E*(cstar+24)*t ≤ cstar)
    (hA : |A-K*w*H| ≤ E*K*w*(t*H+rem))
    (hB : cstar*P*w*H-cstar*E*P*w*(t*H+rem) ≤ B) (hP0 : 0 ≤ P) :
    K*w*H*G-E*(1+16*cstar)*K*rem*w*|G| ≤ A*G+B*|G| := by
  have h1 := mul_le_mul_of_nonneg_right hsmall (mul_nonneg (mul_nonneg hP0 hw) hH)
  have h2 := mul_le_mul_of_nonneg_right hK (mul_nonneg (mul_nonneg (mul_nonneg hE ht) hw) hH)
  have h3 := mul_le_mul_of_nonneg_right hP (mul_nonneg (mul_nonneg (mul_nonneg hc hE) hr) hw)
  have hpay : E*K*w*(t*H+rem) ≤ B+E*(1+16*cstar)*K*rem*w := by
    nlinarith only [h1,h2,h3,hB]
  have hh := coefficient_compensation A B K (w*H) (E*K*w*(t*H+rem))
    (E*(1+16*cstar)*K*rem*w) G (by simpa only [mul_assoc] using hA) hpay
  simpa only [mul_assoc] using hh

/-- The two source errors (ancestor weight and slowly varying mask)
combine into one relative weighted-mask error with a fixed constant. -/
theorem weighted_mask_product_error (wp w p Hp H ε t rem Cw E : ℝ)
    (hwp : 0 ≤ wp) (hw : 0 ≤ w) (hp : 0 ≤ p) (hH : 0 ≤ H)
    (hε : 0 ≤ ε) (ht : 0 ≤ t) (hr : 0 ≤ rem) (hCw : 0 ≤ Cw) (hE : 0 ≤ E)
    (hUpper : wp ≤ 2*p*w) (hWeight : |wp-p*w| ≤ E*t*p*w)
    (hMask : |Hp-H| ≤ Cw*ε*H+Cw*rem) :
    |wp*Hp-p*w*H| ≤ (2*Cw+E+1)*p*w*((ε+t)*H+rem) := by
  let K := 2*Cw+E+1
  have hK1 : 2*Cw ≤ K := by dsimp only [K]; linarith only [hE]
  have hK2 : E ≤ K := by dsimp only [K]; linarith only [hCw]
  have htri : |wp*Hp-p*w*H| ≤ wp*|Hp-H|+|wp-p*w| * H := by
    have heq : wp*Hp-p*w*H=wp*(Hp-H)+(wp-p*w)*H := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (by rw [abs_mul,abs_mul,abs_of_nonneg hwp,abs_of_nonneg hH])
  have hmaskNonneg : 0 ≤ Cw*ε*H+Cw*rem := by positivity
  have hm := mul_le_mul_of_nonneg_left hMask hwp
  have hu := mul_le_mul_of_nonneg_right hUpper hmaskNonneg
  have he := mul_le_mul_of_nonneg_right hWeight hH
  have h1 := mul_le_mul_of_nonneg_right hK1 (mul_nonneg hε hH)
  have h2 := mul_le_mul_of_nonneg_right hK1 hr
  have h3 := mul_le_mul_of_nonneg_right hK2 (mul_nonneg ht hH)
  have hsum : 2*Cw*(ε*H+rem)+E*t*H ≤ K*((ε+t)*H+rem) := by nlinarith only [h1,h2,h3]
  have hs := mul_le_mul_of_nonneg_right hsum (mul_nonneg hp hw)
  change _ ≤ K*p*w*((ε+t)*H+rem)
  nlinarith only [htri,hm,hu,he,hs]

end
end SilverAudit.Transport
