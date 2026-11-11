-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.SmallRankPlateau

namespace SilverAudit.Bands
open Silver
noncomputable section
set_option maxHeartbeats 3000000

theorem plateau_threshold_rank_bound (K : ℕ) (R θ W X c : ℝ)
    (hR : 1 ≤ R) (hE : 2 ≤ Real.exp (c*X/2))
    (hθ : Real.exp ((1-c/nu/2)*X) ≤ θ)
    (hcount : (K : ℝ)*θ^nu ≤ W) (hW : W=R*(Real.exp X)^nu) :
    (K : ℝ)+1 ≤ R*Real.exp (c*X) := by
  let E := Real.exp (c*X/2)
  let t := Real.exp ((1-c/nu/2)*X)
  have ht : 0 < t^nu := Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hid : t^nu*E=(Real.exp X)^nu := by
    dsimp only [t,E]
    rw [← Real.exp_mul,← Real.exp_mul,← Real.exp_add]
    congr 1
    field_simp [ne_of_gt nu_positive]
    <;> ring
  have hK : (K : ℝ) ≤ R*E := by
    apply (mul_le_mul_iff_left₀ ht).mp
    have hm := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Real.exp_nonneg _) hθ nu_positive.le) (Nat.cast_nonneg K)
    calc
      _ = (K : ℝ)*t^nu := by ring
      _ ≤ W := hm.trans hcount
      _ = (R*E)*t^nu := by rw [hW,← hid]; ring
  have hRE : 1 ≤ R*E := by nlinarith
  have hEpow : E^2=Real.exp (c*X) := by
    dsimp [E]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  calc
    _ ≤ 2*(R*E) := by linarith
    _ ≤ R*(E^2) := by nlinarith [Real.exp_pos (c*X/2)]
    _ = _ := by rw [hEpow]

end
end SilverAudit.Bands
