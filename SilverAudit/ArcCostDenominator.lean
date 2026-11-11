-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ArcCostBasic

namespace SilverAudit.ArcCost
open Set SilverAudit.Arc SilverAudit.SignedIntervals
noncomputable section
set_option maxHeartbeats 800000

theorem padding_covers (k : Curvature) : H k+H k/(2*k.val) ≤ c k*padding k := by
  have hk := k.property.1
  have hkmax := k.property.2
  have hc := c_positive k
  have hH := H_positive k
  have heps : 0 < 2*k.val := by positivity
  have heps1 : 2*k.val ≤ 1 := by linarith
  have hh := mul_le_mul_of_nonneg_left (le_max_right 2 (2/c k*(2*k.val+(H k+1)/(2*k.val)))) hc.le
  have he : c k*(2/c k*(2*k.val+(H k+1)/(2*k.val)))=2*(2*k.val+(H k+1)/(2*k.val)) := by
    field_simp
  rw [he] at hh
  have hdiv : H k ≤ H k/(2*k.val) := (le_div_iff₀ heps).mpr
    (mul_le_of_le_one_right hH.le heps1)
  have hpos : 0 < 1/(2*k.val) := by positivity
  have hid : (H k+1)/(2*k.val)=H k/(2*k.val)+1/(2*k.val) := by ring
  rw [hid] at hh
  change H k+H k/(2*k.val) ≤ c k*max 2 _
  rw [hid]
  nlinarith

theorem constant_caps_bound (k : Curvature) (X W : ℝ) (hW : 0 ≤ W)
    (hsize : W ≤ c k*terminalAngle (2*k.val)*Real.exp (terminalAngle (2*k.val)/k.val))
    (hX : X=c k+W/k.val) : X+W ≤ H k := by
  have hk := k.property.1
  have hcoef : 0 ≤ 1+k.val⁻¹ := by positivity
  have hh := mul_le_mul_of_nonneg_left hsize hcoef
  rw [hX]
  unfold H
  rw [div_eq_mul_inv]
  nlinarith

/-- The infimum defining phi is approached by denominators of actual local
arcs, uniformly over arbitrary signed schedules and the final checkpoint. -/
theorem denominator_approximation (n : ℕ) (steps : Fin n → ℝ) (b η : ℝ)
    (hb : 1 < b) (hη : 0 < η) :
    ∃ k : Curvature, ∃ X₀ W₀ W : ℝ, 0 ≤ X₀ ∧ 0 ≤ W₀ ∧ W₀ ≤ W ∧ 0 < W ∧
      Nonempty (LocalWitness (2*k.val) n steps b (affineCost k (prefixMax (List.ofFn steps))) X₀ W₀ W (c k)) ∧
      phi (prefixMax (List.ofFn steps)) ≤ affineCost k (prefixMax (List.ofFn steps)) ∧
      affineCost k (prefixMax (List.ofFn steps)) < phi (prefixMax (List.ofFn steps))+η := by
  let s := prefixMax (List.ofFn steps)
  have hs : 0 ≤ s := prefixMax_nonneg _
  obtain ⟨k,hlo,hhi⟩ := phi_approximate s η hs hη
  have hk := k.property.1
  let P := constantProfile k.val (2*k.val) hk (by positivity)
  obtain ⟨X,W,hX,hW,hsize,hXeq,X₀,W₀,hx,hw,hWW,hbound,hfam⟩ :=
    local_arc (2*k.val) (by positivity) P (constant_geometry k.val hk k.property.2)
      (constant_domain k.val hk k.property.2) n steps b hb
  have hsize' : W ≤ c k*terminalAngle (2*k.val)*Real.exp (terminalAngle (2*k.val)/k.val) := by
    simpa [P,constantProfile,intervalIntegral.integral_const,smul_eq_mul,div_eq_mul_inv,c] using hsize
  have hX' : X=c k+W/k.val := hXeq
  have hcaps := constant_caps_bound k X W hW.le hsize' hX'
  have hH := H_positive k
  have hXH : X ≤ H k := by linarith
  have hWH : W ≤ H k := by linarith
  have hcost : X₀+W₀/(2*k.val) ≤ affineCost k s := by
    have hleft : X₀ ≤ X+c k*s := hbound
    have hright : W₀/(2*k.val) ≤ H k/(2*k.val) := div_le_div_of_nonneg_right (hWW.trans hWH) (by positivity)
    have hpad := padding_covers k
    unfold affineCost
    nlinarith
  exact ⟨k,X₀,W₀,W,hx,hw,hWW,hW,hfam _ hcost,hlo,hhi⟩

end
end SilverAudit.ArcCost
