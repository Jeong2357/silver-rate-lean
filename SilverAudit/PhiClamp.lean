-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.PhiRegularity

namespace SilverAudit.ArcCost
open Set
noncomputable section

def nonnegativePhi (s : ℝ) : ℝ := phi (max s 0)

theorem nonnegativePhi_eq (s : ℝ) (hs : 0 ≤ s) : nonnegativePhi s=phi s := by
  unfold nonnegativePhi
  rw [max_eq_left hs]

theorem nonnegativePhi_positive (s : ℝ) : 0 < nonnegativePhi s := phi_positive _ (le_max_right _ _)

theorem nonnegativePhi_continuous : Continuous nonnegativePhi :=
  phi_continuousOn.comp_continuous (continuous_id.max continuous_const) (fun x => le_max_right x 0)

end
end SilverAudit.ArcCost
