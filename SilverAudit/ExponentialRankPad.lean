-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.FirstBadRank

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 1800000

theorem exponential_pad_weight_identity (R X c : ℝ) :
    R*Real.exp (c*X)*(Real.exp (X/2))^Silver.nu=
      (R*(Real.exp X)^Silver.nu)*Real.exp ((c-Silver.nu/2)*X) := by
  rw [← Real.exp_mul,← Real.exp_mul]
  have he : Real.exp (c*X)*Real.exp (X/2*Silver.nu)=
      Real.exp (X*Silver.nu)*Real.exp ((c-Silver.nu/2)*X) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  calc
    _ = R*(Real.exp (c*X)*Real.exp (X/2*Silver.nu)) := by ring
    _ = _ := by rw [he]; ring

theorem exponential_pad_mass_bound (R X c x W : ℝ) (hx : x ≤ R*Real.exp (c*X))
    (hW : W=R*(Real.exp X)^Silver.nu) :
    x*(Real.exp (X/2))^Silver.nu ≤ W*Real.exp ((c-Silver.nu/2)*X) := by
  have hh := mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg (Real.exp_nonneg (X/2)) Silver.nu)
  rw [exponential_pad_weight_identity,← hW] at hh
  exact hh

/-- A rank inside the exponential window whose weight is at least kappa W
must lie above the square-root pad. -/
theorem rank_above_exponential_pad (R X c x W a κ : ℝ) (hx0 : 0 ≤ x) (ha0 : 0 ≤ a)
    (hx : x ≤ R*Real.exp (c*X)) (hW : 0 < W) (hW_eq : W=R*(Real.exp X)^Silver.nu)
    (hsmall : Real.exp ((c-Silver.nu/2)*X) < κ) (hweight : κ*W ≤ x*a^Silver.nu) :
    Real.exp (X/2) < a := by
  by_contra hn
  have hab : a ≤ Real.exp (X/2) := le_of_not_gt hn
  have hp := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha0 hab Silver.nu_positive.le) hx0
  have hpad := exponential_pad_mass_bound R X c x W hx hW_eq
  have hκ := mul_lt_mul_of_pos_left hsmall hW
  nlinarith

end
end SilverAudit.Bands
