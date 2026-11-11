-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CompleteChainInputs

namespace SilverAudit.Tiles
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 5600000

theorem eventually_depth_geometric_budget (A r K c : ℝ) (hA : 0<A) (hA1 : A<1) (hr : 0<r) (hc : 0<c) :
    ∀ᶠ u : ℝ in atTop,K*u^(-r) ≤ c*A^(2*tileDepth u+2) := by
  have hAi : 1<A⁻¹ := (one_lt_inv₀ hA).mpr hA1
  have hB : 1<A⁻¹^2 := by nlinarith only [hAi]
  have heq : (fun u : ℝ => K*u^(-r)/A^(2*tileDepth u+2))=
      fun u : ℝ => (K/A^2)*(u^(-r)*(A⁻¹^2)^(tileDepth u)) := by
    funext u
    have hp : A^(2*tileDepth u+2)=A^2*(A^2)^(tileDepth u) := by rw [pow_add,pow_mul]; ring
    rw [hp]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]
    ring
  have hlim : Tendsto (fun u : ℝ => K*u^(-r)/A^(2*tileDepth u+2)) atTop (nhds 0) := by
    rw [heq]
    simpa only [mul_zero] using (tileDepth_power_decay (A⁻¹^2) r hB hr).const_mul (K/A^2)
  exact (hlim.eventually_le_const hc).mono (fun u hu => (div_le_iff₀ (pow_pos hA _)).mp hu)

/-- The exact logarithmic depth absorbs every signed negative-mass loss
in the source exponents, including the smaller terminal beta. -/
theorem logDepth_negative_budget (A a γ C c cneg : ℝ)
    (hA : 0<A) (hA1 : A<1) (hγ : 0 ≤ γ) (hgap : 2*γ<a) (hc : 0<c) (hcneg : 0<cneg) :
    ∀ᶠ u : ℝ in atTop,C*u^(-a+γ) ≤
      cneg*(min (A^(tileDepth u)/8) ((phaseReference/2)*(c*u^(-γ))))*A^(tileDepth u+2) := by
  let base := min (1/8) (phaseReference*c/2)
  have hp := shape_reference_positive.1
  have hbase : 0<base := lt_min (by norm_num) (div_pos (mul_pos hp hc) (by norm_num))
  have hevent := eventually_depth_geometric_budget A (a-2*γ) C (cneg*base) hA hA1
    (by linarith) (mul_pos hcneg hbase)
  filter_upwards [hevent,eventually_ge_atTop (1:ℝ)] with u hbudget hu
  have hu0 : 0<u := lt_of_lt_of_le (by norm_num) hu
  let d := tileDepth u
  have hAp : 0 ≤ A^d := (pow_pos hA _).le
  have hAp1 : A^d ≤ 1 := pow_le_one₀ hA.le hA1.le
  have hUp : 0 ≤ u^(-γ) := Real.rpow_nonneg hu0.le _
  have hUp1 : u^(-γ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu (neg_nonpos.mpr hγ)
  have hmin : base*A^d*u^(-γ) ≤ min (A^d/8) ((phaseReference/2)*(c*u^(-γ))) := by
    apply le_min
    · calc
        _ ≤ base*A^d := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hUp1 (mul_nonneg hbase.le hAp)
        _ ≤ A^d/8 := by
          have hh := mul_le_mul_of_nonneg_right (min_le_left (1/8:ℝ) (phaseReference*c/2)) hAp
          simpa only [base,div_eq_mul_inv,mul_comm,one_mul] using hh
    · calc
        _ ≤ base*u^(-γ) := by
          have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAp1 hbase.le) hUp
          simpa only [mul_one] using hh
        _ ≤ (phaseReference/2)*(c*u^(-γ)) := by
          have hh := mul_le_mul_of_nonneg_right (min_le_right (1/8:ℝ) (phaseReference*c/2)) hUp
          have heq : (phaseReference*c/2)*u^(-γ)=(phaseReference/2)*(c*u^(-γ)) := by ring
          rwa [heq] at hh
  have hleft : u^(-γ)*(C*u^(-(a-2*γ)))=C*u^(-a+γ) := by
    calc
      _ = C*(u^(-γ)*u^(-(a-2*γ))) := by ring
      _ = _ := by
        have heq : -γ+(-(a-2*γ))=-a+γ := by ring
        rw [← Real.rpow_add hu0,heq]
  calc
    C*u^(-a+γ) ≤ u^(-γ)*((cneg*base)*A^(2*d+2)) := by
      rw [← hleft]
      exact mul_le_mul_of_nonneg_left hbudget hUp
    _ = cneg*(base*A^d*u^(-γ))*A^(d+2) := by
      have hp : A^(2*d+2)=A^d*A^(d+2) := by rw [← pow_add]; congr 1; omega
      rw [hp]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin hcneg.le) (pow_pos hA _).le

/-- Uniform form ready for the actual counterexample-band estimates:
all root negative-mass and exterior-height ratios are quantified after
the threshold, rather than supplied as an asymptotic assumption. -/
theorem eventual_root_negative_budget (A a γ C c cneg : ℝ)
    (hA : 0<A) (hA1 : A<1) (hγ : 0 ≤ γ) (hgap : 2*γ<a) (hc : 0<c) (hcneg : 0<cneg) :
    ∀ᶠ u : ℝ in atTop,∀ R N : ℝ,c*u^(-γ) ≤ R → N ≤ C*u^(-a+γ) →
      N ≤ cneg*(min (A^(tileDepth u)/8) ((phaseReference/2)*R))*A^(tileDepth u+2) := by
  filter_upwards [logDepth_negative_budget A a γ C c cneg hA hA1 hγ hgap hc hcneg] with u hu
  intro R N hR hN
  have hmin := min_le_min (le_refl (A^(tileDepth u)/8))
    (mul_le_mul_of_nonneg_left hR (div_pos shape_reference_positive.1 (by norm_num : (0:ℝ)<2)).le)
  exact hN.trans (hu.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hmin hcneg.le) (pow_pos hA _).le))

end
end SilverAudit.Tiles
