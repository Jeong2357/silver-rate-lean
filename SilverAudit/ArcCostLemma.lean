-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ArcCostAsymptotic

namespace SilverAudit.ArcCost
open Set
noncomputable section

/-- All scalar bounds on the paper's actual infimum cost, with a common
positive constant for the linear and asymptotic upper estimates. -/
theorem arc_cost_bounds : ConcaveOn ℝ (Ici 0) phi ∧ StrictMonoOn phi (Ici 0) ∧
    (∀ s : ℝ, 0 ≤ s → s+2 ≤ phi s) ∧
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → phi s+t ≤ phi (s+t)) ∧
    ∃ C > 0, ∃ s₀ > 0,
      (∀ s : ℝ, 0 ≤ s → phi s ≤ C*(1+s)) ∧
      (∀ s : ℝ, s₀ ≤ s → phi s ≤ s*(1+C/Real.log s)) := by
  obtain ⟨C₁,hC₁,hlin⟩ := phi_linear_upper
  obtain ⟨C₂,hC₂,s₀,hs₀,hasym⟩ := phi_asymptotic_upper
  refine ⟨phi_concave,phi_strictMono,phi_lower,phi_increment,max C₁ C₂,
    hC₁.trans_le (le_max_left _ _),max s₀ (Real.exp 1),lt_max_of_lt_left hs₀,?_,?_⟩
  · intro s hs
    exact (hlin s hs).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  · intro s hs
    have hpos : 0 < s := (Real.exp_pos 1).trans_le ((le_max_right _ _).trans hs)
    have hlog : 1 ≤ Real.log s := (Real.le_log_iff_exp_le hpos).mpr ((le_max_right _ _).trans hs)
    have h := hasym s ((le_max_left _ _).trans hs)
    have hc := div_le_div_of_nonneg_right (le_max_right C₁ C₂) (by linarith : 0 ≤ Real.log s)
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hc) hpos.le)

end
end SilverAudit.ArcCost
