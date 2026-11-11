-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RankJumpData

namespace SilverAudit.Bands
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2400000

/-- Integral bound for the actual finite threshold cut function. All analytic
inputs follow from the pointwise lemma and its consecutive gain budget. -/
theorem rank_integral_budget (n : ℕ) (h : Fin n → ℝ) (B Λ L H C W u M : ℝ)
    (hLH : L ≤ H) (hC : 0 ≤ C) (hW : 0 ≤ W) (hu : 0 < u)
    (hwidth : H-L ≤ M*u)
    (hbudget : EffectiveGainBudget n h B Λ L H (C*W))
    (hboundary : Real.exp (Silver.nu*H)*(effectiveRankLog n h B Λ H-Real.log Λ) ≤ C*W)
    (hfloor : ∀ y ∈ Icc L H,-(C*W/u) ≤ Real.exp (Silver.nu*y)*(effectiveRankLog n h B Λ y-Real.log Λ)) :
    (∫ y in L..H,Real.exp (Silver.nu*y)*max (effectiveRankLog n h B Λ y-Real.log Λ) 0) ≤
      (2*C/Silver.nu+C*M)*W := by
  obtain ⟨N,g,t,ht,hmono,hprefix,hrep⟩ := rank_jump_data n h B Λ L H (C*W) (mul_nonneg hC hW) hbudget
  have hfloor' : ∀ᵐ y ∂volume,y ∈ Icc L H →
      -(C*W/u) ≤ Real.exp (Silver.nu*y)*jumpLog g t N (effectiveRankLog n h B Λ H-Real.log Λ) y := by
    filter_upwards [hrep] with y hy
    intro hymem
    rw [← hy hymem]
    exact hfloor y hymem
  have hb := integrated_jump_scaled g t N Silver.nu (effectiveRankLog n h B Λ H-Real.log Λ)
    L H C W u M Silver.nu_positive hLH hC hW hu hwidth ht hmono hprefix hboundary hfloor'
  have heq : (∫ y in L..H,Real.exp (Silver.nu*y)*max (effectiveRankLog n h B Λ y-Real.log Λ) 0)=
      ∫ y in L..H,Real.exp (Silver.nu*y)*max
        (jumpLog g t N (effectiveRankLog n h B Λ H-Real.log Λ) y) 0 := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hrep] with y hy hymem
    have hymem' : y ∈ Icc L H := by
      rw [uIoc_of_le hLH] at hymem
      exact ⟨hymem.1.le,hymem.2⟩
    rw [hy hymem']
  rw [heq]
  exact hb

end
end SilverAudit.Bands
