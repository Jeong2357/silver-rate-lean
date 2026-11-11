-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.BinarySplit

namespace SilverAudit.Capacity
noncomputable section
set_option maxHeartbeats 1600000

def capacityValue (n : ℕ) (Λ : ℝ) : ℝ := (capacity n Λ).toReal

theorem minimum_le_capacity (n : ℕ) (h : Fin n → ℝ) (Λ : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hΛ : 0 ≤ Λ) : minimumValue n h Λ ≤ capacityValue n Λ := by
  exact ENNReal.toReal_mono (capacity_finite n Λ hΛ)
    (le_iSup (fun g : {g : Fin n → ℝ // ∀ i, 0 ≤ g i} => cutValue n g.val Λ) ⟨h,hh⟩)

/-- The binary decomposition is derived for the actual capacity supremum.
Its two child parameters are actual restricted minima. -/
theorem capacity_binary (n : ℕ) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    ∃ (l r : ℕ) (x y : ℝ), l+r+1=n+1 ∧
      ArcCost.phi 0 ≤ x ∧ ArcCost.phi 0 ≤ y ∧
      x ≤ capacityValue l 0 ∧ y ≤ capacityValue r Λ ∧
      x < capacityValue (n+1) Λ ∧ y < capacityValue (n+1) Λ ∧
      ArcCost.inversePhi (capacityValue (n+1) Λ)=
        ArcCost.inversePhi x+ArcCost.inversePhi y+2+x*y/capacityValue (n+1) Λ := by
  obtain ⟨h,j,hh,hcap,hE,hS⟩ := capacity_principal n Λ hΛ
  let S := checkpointSplit (n+1) h j
  have hJ : capacityValue (n+1) Λ=minimumValue (n+1) h Λ := congrArg ENNReal.toReal hcap
  have hl := S.left_nonneg hh
  have hr := S.right_nonneg hh
  have hls : 0 ≤ (List.ofFn S.left).sum := List.sum_nonneg (by simpa using hl)
  have hrs : 0 ≤ (List.ofFn S.right).sum+Λ := add_nonneg (List.sum_nonneg (by simpa using hr)) hΛ
  have hls0 : 0 ≤ (List.ofFn S.left).sum+0 := by simpa using hls
  have hsum : 0 ≤ (List.ofFn h).sum+Λ := add_nonneg (List.sum_nonneg (fun x hx => by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact hh i)) hΛ
  have hq : 2 < h j := hS.1 j (by simp [singletonMask])
  obtain ⟨hL,hR⟩ := principal_subproblems (n+1) h j Λ hh hΛ hS S
  have hEeq := hE.2
  rw [realCutCost_empty,zero_add] at hEeq
  refine ⟨S.leftSize,S.rightSize,minimumValue S.leftSize S.left 0,minimumValue S.rightSize S.right Λ,
    S.sizes,?_,?_,minimum_le_capacity _ _ 0 hl le_rfl,minimum_le_capacity _ _ Λ hr hΛ,?_,?_,?_⟩
  · rw [hL]
    exact ArcCost.phi_strictMono.monotoneOn (by change (0 : ℝ) ≤ 0; rfl) hls hls
  · rw [hR]
    exact ArcCost.phi_strictMono.monotoneOn (by change (0 : ℝ) ≤ 0; rfl) hrs hrs
  · rw [hJ,← hEeq,hL]
    apply ArcCost.phi_strictMono hls hsum
    rw [S.mass]
    linarith
  · rw [hJ,← hEeq,hR]
    apply ArcCost.phi_strictMono hrs hsum
    rw [S.mass]
    linarith
  · rw [hJ]
    exact principal_inverse_identity (n+1) h j Λ hh hΛ hE hS S

end
end SilverAudit.Capacity
