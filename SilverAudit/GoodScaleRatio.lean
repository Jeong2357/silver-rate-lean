-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GoodMasses
import SilverAudit.RatioPerturbation

namespace SilverAudit.Bands
open Silver
noncomputable section
set_option maxHeartbeats 1000000

def edgeRatioConstant : ℝ := 2*((2*rho)*rho^2+rho*goodMassConstant)/(rho^2)^2

theorem edgeRatioConstant_positive : 0 < edgeRatioConstant := by
  unfold edgeRatioConstant
  have hr := rho_positive
  have hK := goodMassConstant_positive
  positivity

/-- The common padded child mass determines the ratio of adjacent pivot scales. -/
theorem good_scale_ratio : ∃ δ > 0, ∀ Z tp tc η : ℝ, 0 < Z → 0 < tp → 0 < tc →
    0 ≤ η → η ≤ δ → |Z/tp-rho| ≤ 2*rho*η → |Z/tc-rho^2| ≤ goodMassConstant*η →
    |tc/tp-rho⁻¹| ≤ edgeRatioConstant*η := by
  let δ := min 1 (rho^2/(2*goodMassConstant))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos (sq_pos_of_pos rho_positive) (by linarith [goodMassConstant_positive]))
  refine ⟨δ,hδ,fun Z tp tc η hZ htp htc hη hηδ hp hc => ?_⟩
  have hηK : goodMassConstant*η ≤ rho^2/2 := by
    have h := (le_div_iff₀ (show 0 < 2*goodMassConstant by linarith [goodMassConstant_positive])).mp
      (hηδ.trans (min_le_right _ _))
    nlinarith
  have hv : rho^2/2 ≤ Z/tc := by have h := (abs_le.mp hc).1; linarith
  have h := Calculus.ratio_perturbation (Z/tp) (Z/tc) rho (rho^2) (2*rho) goodMassConstant η
    rho_positive (sq_pos_of_pos rho_positive) (by linarith [rho_positive]) goodMassConstant_positive.le hη hv hp hc
  have he : (Z/tp)/(Z/tc)=tc/tp := by field_simp [hZ.ne',htp.ne',htc.ne'] <;> ring
  have he0 : rho/rho^2=rho⁻¹ := by field_simp [rho_positive.ne']
  rw [he,he0] at h
  exact h

end
end SilverAudit.Bands
