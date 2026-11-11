-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ConcavePowerSum

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 1800000

theorem padded_massPotential_bound (gaps : List (List ℝ)) (B Λ : ℝ) (hB : 0 ≤ B) (hΛ : 0 ≤ Λ) :
    massPotential (paddedGapMasses gaps B Λ) ≤
      massPotential (gaps.map positiveMass)+(gaps.length : ℝ)*B^Silver.nu+Λ^Silver.nu := by
  induction gaps with
  | nil =>
    simp only [paddedGapMasses,massPotential,List.map_nil,List.sum_nil,List.length_nil,Nat.cast_zero,zero_mul,zero_add]
    exact Real.rpow_nonneg hΛ _
  | cons gap rest ih =>
    have hm0 := prefixMax_nonneg gap
    have hM0 := positiveMass_nonneg gap
    have hm := Real.rpow_le_rpow hm0 (prefixMax_le_positiveMass gap) Silver.nu_positive.le
    have hsplit := Real.rpow_add_le_add_rpow hm0 hB Silver.nu_positive.le Silver.nu_lt_one.le
    cases rest with
    | nil =>
      have hlast := Real.rpow_add_le_add_rpow (add_nonneg hm0 hB) hΛ Silver.nu_positive.le Silver.nu_lt_one.le
      simp only [paddedGapMasses,massPotential,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        List.length_cons,List.length_nil,Nat.cast_add,Nat.cast_zero,Nat.cast_one,zero_add,one_mul,add_zero]
      linarith
    | cons next rest =>
      rw [paddedGapMasses_cons gap (next::rest) B Λ (by simp)]
      have hpot : massPotential ((prefixMax gap+B)::paddedGapMasses (next::rest) B Λ)=
          (prefixMax gap+B)^Silver.nu+massPotential (paddedGapMasses (next::rest) B Λ) := rfl
      rw [hpot]
      simp only [List.map_cons,massPotential,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at ih ⊢
      nlinarith

/-- A sharp concavity bound for signed padded gap power, using only the
actual total unselected positive mass and the actual number of gaps. -/
theorem padded_massPotential_total_bound (gaps : List (List ℝ)) (B Λ : ℝ) (hB : 0 ≤ B) (hΛ : 0 ≤ Λ) :
    massPotential (paddedGapMasses gaps B Λ) ≤
      (gaps.length : ℝ)^(1-Silver.nu)*(gaps.map positiveMass).sum^Silver.nu+
      (gaps.length : ℝ)*B^Silver.nu+Λ^Silver.nu := by
  have hlocal := padded_massPotential_bound gaps B Λ hB hΛ
  have hpower := silver_massPotential_bound (gaps.map positiveMass) (by
    intro x hx
    obtain ⟨gap,hgap,rfl⟩ := List.mem_map.mp hx
    exact positiveMass_nonneg gap)
  rw [List.length_map] at hpower
  linarith

end
end SilverAudit.Bands
