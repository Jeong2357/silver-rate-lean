-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.MergeCost

namespace SilverAudit.Capacity
noncomputable section
set_option maxHeartbeats 1600000

theorem capacityValue_zero (Λ : ℝ) (hΛ : 0 ≤ Λ) : capacityValue 0 Λ=ArcCost.phi Λ := by
  unfold capacityValue
  rw [capacity_zero Λ hΛ,ENNReal.toReal_ofReal (ArcCost.phi_positive Λ hΛ).le]

theorem capacityValue_positive (n : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) : 0 < capacityValue n Λ := by
  have hbound := ENNReal.toReal_mono (capacity_finite n Λ hΛ) (capacity_lower_phi n Λ hΛ)
  rw [ENNReal.toReal_ofReal (ArcCost.phi_positive Λ hΛ).le] at hbound
  exact (ArcCost.phi_positive Λ hΛ).trans_le hbound

/-- Strong induction applies the derived binary split to the actual capacity,
including the terminal padding on exactly the right child. -/
theorem capacity_power_induction (a C : ℝ) (ha : 0 < a)
    (hmerge : ∀ x y J : ℝ, ArcCost.phi 0 ≤ x → ArcCost.phi 0 ≤ y → x < J → y < J →
      ArcCost.inversePhi J=ArcCost.inversePhi x+ArcCost.inversePhi y+2+x*y/J →
      J^a+C ≤ (x^a+C)+(y^a+C)) (n : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    (capacityValue n Λ)^a+C ≤ (n : ℝ)*((ArcCost.phi 0)^a+C)+((ArcCost.phi Λ)^a+C) := by
  induction n using Nat.strong_induction_on generalizing Λ with
  | h n ih =>
    cases n with
    | zero => simp [capacityValue_zero Λ hΛ]
    | succ n =>
      obtain ⟨l,r,x,y,hsizes,hx,hy,hxc,hyc,hxJ,hyJ,heq⟩ := capacity_binary n Λ hΛ
      have hl : l < n+1 := by omega
      have hr : r < n+1 := by omega
      have hL := ih l hl 0 le_rfl
      have hR := ih r hr Λ hΛ
      have hm := hmerge x y (capacityValue (n+1) Λ) hx hy hxJ hyJ heq
      have hx0 : 0 ≤ x := (ArcCost.phi_positive 0 (by norm_num)).le.trans hx
      have hy0 : 0 ≤ y := (ArcCost.phi_positive 0 (by norm_num)).le.trans hy
      have hpL := Real.rpow_le_rpow hx0 hxc ha.le
      have hpR := Real.rpow_le_rpow hy0 hyc ha.le
      have hs : (l : ℝ)+(r : ℝ)+1=(n+1 : ℕ) := by exact_mod_cast hsizes
      have hweighted := congrArg (fun t : ℝ => t*((ArcCost.phi 0)^a+C)) hs
      push_cast at hs hweighted ⊢
      nlinarith

/-- A uniform polynomial moment bound at every exponent below nu. -/
theorem capacity_power_bound (a : ℝ) (ha : 0 < a) (haν : a < Silver.nu) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ Λ : ℝ, 0 ≤ Λ →
      (capacityValue n Λ)^a ≤ (n : ℝ)*((ArcCost.phi 0)^a+C)+(ArcCost.phi Λ)^a := by
  obtain ⟨C,hC,hmerge⟩ := exists_merge_cost a ha haν
  refine ⟨C,hC,fun n Λ hΛ => ?_⟩
  have h := capacity_power_induction a C ha hmerge n Λ hΛ
  linarith

end
end SilverAudit.Capacity
