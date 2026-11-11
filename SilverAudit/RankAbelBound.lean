-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RankAbel

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 1800000

/-- The finite Abel budget with the exact rank-weight drift coefficient.
It applies to the proved split accounting once the pointwise mixed floor
has been transferred to the padded logarithmic costs. -/
theorem rank_energy_abel_bound (P L w E : ℕ → ℝ) (C d offset : ℝ) (n : ℕ)
    (hC : 0 ≤ C) (hw : 0 ≤ w n) (hdec : ∀ j < n, w (j+1) ≤ w j)
    (hL : ∀ j : ℕ, 1 ≤ j → j ≤ n+1 → -d*((j : ℝ)+offset) ≤ L j)
    (hstep : ∀ j < n+1, P j-P (j+1)=C*w j*(L j-L (j+1))-E j) :
    P 0-C*w 0*L 0+(∑ j ∈ Finset.range (n+1),E j) ≤
      P (n+1)+C*d*((1+offset)*w 0+(∑ j ∈ Finset.range n,w (j+1))) := by
  have hidentity := rank_energy_abel_identity P L w E C n hstep
  have hboundary := mul_le_mul_of_nonneg_left (hL (n+1) (by omega) le_rfl) hw
  push_cast at hboundary
  have hsum : (∑ j ∈ Finset.range n, (w j-w (j+1))*(-d*((j : ℝ)+1+offset))) ≤
      ∑ j ∈ Finset.range n, (w j-w (j+1))*L (j+1) := by
    apply Finset.sum_le_sum
    intro j hj
    have hd : 0 ≤ w j-w (j+1) := sub_nonneg.mpr (hdec j (Finset.mem_range.mp hj))
    have hl := hL (j+1) (by omega) (by have := Finset.mem_range.mp hj; omega)
    push_cast at hl
    exact mul_le_mul_of_nonneg_left hl hd
  have hscale : (∑ j ∈ Finset.range n, (w j-w (j+1))*(-d*((j : ℝ)+1+offset)))=
      -d*(∑ j ∈ Finset.range n, (w j-w (j+1))*((j : ℝ)+1+offset)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hscale] at hsum
  have hdrift := rank_weight_drift w n offset
  have htotal : -d*((1+offset)*w 0+(∑ j ∈ Finset.range n,w (j+1))) ≤
      w n*L (n+1)+(∑ j ∈ Finset.range n,(w j-w (j+1))*L (j+1)) := by
    rw [← hdrift]
    nlinarith
  have hm := mul_le_mul_of_nonneg_left htotal hC
  nlinarith

end
end SilverAudit.Bands
