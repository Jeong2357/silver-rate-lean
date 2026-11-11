-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CapacityInduction

namespace SilverAudit.Capacity
noncomputable section
set_option maxHeartbeats 1600000

/-- The full bands-capacity lemma for the actual supremum of the actual
finite checkpoint minima. The constant is uniform in length and padding. -/
theorem bands_capacity (a : ℝ) (ha : 0 < a) (haν : a < Silver.nu) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, ∀ Λ : ℝ, 0 ≤ Λ →
      capacity n Λ ≤ ENNReal.ofReal (K*((n : ℝ)+1+(1+Λ)^a)^(1/a)) := by
  obtain ⟨C,hC,hbound⟩ := capacity_power_bound a ha haν
  let k := ArcCost.phi 0+2
  have hφ := ArcCost.phi_positive 0 (by norm_num)
  have hk : 0 < k := by dsimp [k]; linarith
  let M := (ArcCost.phi 0)^a+C
  have hM : 0 < M := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hφ a) hC
  let D := M+k^a
  have hD : 0 < D := add_pos hM (Real.rpow_pos_of_pos hk a)
  refine ⟨D^(1/a),Real.rpow_pos_of_pos hD _,fun n Λ hΛ => ?_⟩
  have hp := hbound n Λ hΛ
  have hφΛ : ArcCost.phi Λ ≤ k*(1+Λ) := by
    have h := ArcCost.phi_upper_increment 0 Λ le_rfl hΛ
    rw [zero_add] at h
    have hmul := mul_nonneg hφ.le hΛ
    dsimp only [k]
    nlinarith
  have hφpow := Real.rpow_le_rpow (ArcCost.phi_positive Λ hΛ).le hφΛ ha.le
  rw [Real.mul_rpow hk.le (by linarith : 0 ≤ 1+Λ)] at hφpow
  have hDM : M ≤ D := le_add_of_nonneg_right (Real.rpow_nonneg hk.le a)
  have hDk : k^a ≤ D := le_add_of_nonneg_left hM.le
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hB : 0 ≤ (1+Λ)^a := Real.rpow_nonneg (by linarith) a
  have hm := mul_le_mul_of_nonneg_left hDM hn
  have hb := mul_le_mul_of_nonneg_right hDk hB
  have htotal : (capacityValue n Λ)^a ≤ D*((n : ℝ)+1+(1+Λ)^a) := by
    dsimp only [M] at hm
    nlinarith
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (capacityValue_positive n Λ hΛ).le a) htotal
    (by positivity : 0 ≤ 1/a)
  rw [← Real.rpow_mul (capacityValue_positive n Λ hΛ).le,
    show a*(1/a)=1 by field_simp,Real.rpow_one,
    Real.mul_rpow hD.le (by positivity : 0 ≤ (n : ℝ)+1+(1+Λ)^a)] at hroot
  have hof := ENNReal.ofReal_le_ofReal hroot
  rw [show ENNReal.ofReal (capacityValue n Λ)=capacity n Λ from
    ENNReal.ofReal_toReal (capacity_finite n Λ hΛ)] at hof
  exact hof

end
end SilverAudit.Capacity
