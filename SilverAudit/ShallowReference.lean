-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ShallowEmbedding

namespace SilverAudit.Shallow
open Silver Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 3600000

abbrev ClockParam := Fin 6 → ℝ
def reference : ClockParam := ![1,rho⁻¹,1,1,1,rho^2]
def clockHeight (θ : ClockParam) : ℝ := θ 0+θ 1
def clockRatio (θ : ClockParam) : ℝ := θ 2/θ 3
def clockD (θ : ClockParam) : ℝ := θ 0*(clockHeight θ+θ 2)/(θ 1*θ 2)
def normOffsetRatio (θ : ClockParam) : ℝ := clockHeight θ/(θ 1*clockRatio θ*clockD θ)
def normHeightRatio (θ : ClockParam) : ℝ := θ 0/(θ 1*clockD θ)
def normSlopeRatio (θ : ClockParam) : ℝ := 1/(clockRatio θ*clockD θ)
def frozenRatio (θ : ClockParam) : ℝ := clockRatio θ*θ 4/clockHeight θ
def fallbackHeightRatio (θ : ClockParam) : ℝ := clockHeight θ/θ 5

theorem inverse_rho_identity : rho⁻¹=rho-2 := by
  have hm : rho*(rho-2)=1 := by nlinarith [rho_square]
  calc
    _ = rho⁻¹*1 := by ring
    _ = rho⁻¹*(rho*(rho-2)) := by rw [hm]
    _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ rho_positive.ne',one_mul]

theorem clockD_reference : clockD reference=rho^2 := by
  change 1*(1+rho⁻¹+1)/(rho⁻¹*1)=rho^2
  rw [rho_square]
  field_simp [rho_positive.ne']
  <;> ring

theorem clockRatio_reference : clockRatio reference=1 := by change (1:ℝ)/1=1; norm_num

theorem norm_ratios_reference :
    normOffsetRatio reference=(rho+1)/rho^2 ∧ normHeightRatio reference=rho⁻¹ ∧
      normSlopeRatio reference=1/rho^2 := by
  unfold normOffsetRatio normHeightRatio normSlopeRatio
  rw [clockD_reference,clockRatio_reference]
  change (1+rho⁻¹)/(rho⁻¹*1*rho^2)=(rho+1)/rho^2 ∧ 1/(rho⁻¹*rho^2)=rho⁻¹ ∧ 1/(1*rho^2)=1/rho^2
  constructor
  · field_simp [rho_positive.ne'] <;> ring
  constructor
  · field_simp [rho_positive.ne']
  · ring

theorem frozenRatio_reference : frozenRatio reference=1/Real.sqrt 2 := by
  unfold frozenRatio
  rw [clockRatio_reference]
  change 1*1/(1+rho⁻¹)=1/Real.sqrt 2
  have heq : 1+rho⁻¹=Real.sqrt 2 := by rw [inverse_rho_identity]; unfold rho; ring
  rw [heq]
  ring

theorem fallbackHeightRatio_reference : fallbackHeightRatio reference=Real.sqrt 2*rho⁻¹^2 := by
  change (1+rho⁻¹)/rho^2=Real.sqrt 2*rho⁻¹^2
  have heq : 1+rho⁻¹=Real.sqrt 2 := by rw [inverse_rho_identity]; unfold rho; ring
  rw [heq]
  ring

theorem continuousAt_clock_functions :
    ContinuousAt clockHeight reference ∧ ContinuousAt clockRatio reference ∧ ContinuousAt clockD reference ∧
      ContinuousAt normOffsetRatio reference ∧ ContinuousAt normHeightRatio reference ∧
      ContinuousAt normSlopeRatio reference ∧ ContinuousAt frozenRatio reference ∧ ContinuousAt fallbackHeightRatio reference := by
  have h1 : reference 1 ≠ 0 := by change rho⁻¹ ≠ 0; exact inv_ne_zero rho_positive.ne'
  have hρ := rho_positive
  have h2 : reference 2 ≠ 0 := by change (1:ℝ) ≠ 0; norm_num
  have h3 : reference 3 ≠ 0 := by change (1:ℝ) ≠ 0; norm_num
  have h5 : reference 5 ≠ 0 := by change rho^2 ≠ 0; positivity
  have hH : clockHeight reference ≠ 0 := by change 1+rho⁻¹ ≠ 0; positivity
  have ha : clockRatio reference ≠ 0 := by rw [clockRatio_reference]; norm_num
  have hD : clockD reference ≠ 0 := by rw [clockD_reference]; positivity
  have hci (i : Fin 6) : ContinuousAt (fun θ : ClockParam => θ i) reference := (continuous_apply i).continuousAt
  have hcH : ContinuousAt clockHeight reference := (hci 0).add (hci 1)
  have hca : ContinuousAt clockRatio reference := (hci 2).div (hci 3) h3
  have hcD : ContinuousAt clockD reference :=
    ((hci 0).mul (hcH.add (hci 2))).div ((hci 1).mul (hci 2)) (mul_ne_zero h1 h2)
  refine ⟨hcH,hca,hcD,?_,?_,?_,?_,?_⟩
  · exact hcH.div (((hci 1).mul hca).mul hcD) (mul_ne_zero (mul_ne_zero h1 ha) hD)
  · exact (hci 0).div ((hci 1).mul hcD) (mul_ne_zero h1 hD)
  · exact continuousAt_const.div (hca.mul hcD) (mul_ne_zero ha hD)
  · exact (hca.mul (hci 4)).div hcH hH
  · exact hcH.div (hci 5) h5

end
end SilverAudit.Shallow
