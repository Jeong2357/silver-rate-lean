-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CounterexampleBandBoundaries

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 3000000

theorem rpow_padding_variation (x B : ℝ) (hx : 0 ≤ x) (hB : 1 ≤ B) :
    0 ≤ (x+B)^Silver.nu-(x+1)^Silver.nu ∧ |(x+B)^Silver.nu-(x+1)^Silver.nu| ≤ B^Silver.nu := by
  have hmono := Real.rpow_le_rpow (by linarith : 0 ≤ x+1) (by linarith : x+1 ≤ x+B) Silver.nu_positive.le
  have hsplit : (x+B)^Silver.nu ≤ (x+1)^Silver.nu+(B-1)^Silver.nu := by
    have hh := Real.rpow_add_le_add_rpow (by linarith : 0 ≤ x+1) (by linarith : 0 ≤ B-1)
      Silver.nu_positive.le Silver.nu_lt_one.le
    convert hh using 1 <;> ring
  have hsmall := Real.rpow_le_rpow (by linarith : 0 ≤ B-1) (by linarith : B-1 ≤ B) Silver.nu_positive.le
  have hnonneg : 0 ≤ (x+B)^Silver.nu-(x+1)^Silver.nu := sub_nonneg.mpr hmono
  exact ⟨hnonneg,by rw [abs_of_nonneg hnonneg]; linarith⟩

theorem ScheduleTree.paddedMass_power_variation (T : ScheduleTree) (p : List Bool) (B Λ : ℝ)
    (hB : 1 ≤ B) (hΛ : 0 ≤ Λ) :
    0 ≤ (T.paddedMass p B Λ)^Silver.nu-(T.paddedMass p 1 Λ)^Silver.nu ∧
      |(T.paddedMass p B Λ)^Silver.nu-(T.paddedMass p 1 Λ)^Silver.nu| ≤ B^Silver.nu := by
  let x := prefixMax (T.descend p).schedule+terminalPathPadding p Λ
  have hx : 0 ≤ x := add_nonneg (prefixMax_nonneg _) (terminalPathPadding_nonneg p Λ hΛ)
  have hmassB : T.paddedMass p B Λ=x+B := by unfold paddedMass; dsimp [x]; ring
  have hmass1 : T.paddedMass p 1 Λ=x+1 := by unfold paddedMass; dsimp [x]; ring
  rw [hmassB,hmass1]
  exact rpow_padding_variation x B hx hB

/-- Changing the pad changes one actual signed split decrease by at most
three padded power errors, for the parent and its two children. -/
theorem ScheduleTree.splitDrop_pad_variation (T : ScheduleTree) (p : List Bool) (B Λ : ℝ)
    (hB : 1 ≤ B) (hΛ : 0 ≤ Λ) :
    |T.splitDrop p B Λ-T.splitDrop p 1 Λ| ≤ 3*B^Silver.nu := by
  have hP := (T.paddedMass_power_variation p B Λ hB hΛ).2
  have hL := (T.paddedMass_power_variation (p++[false]) B Λ hB hΛ).2
  have hR := (T.paddedMass_power_variation (p++[true]) B Λ hB hΛ).2
  let dP := (T.paddedMass p B Λ)^Silver.nu-(T.paddedMass p 1 Λ)^Silver.nu
  let dL := (T.paddedMass (p++[false]) B Λ)^Silver.nu-(T.paddedMass (p++[false]) 1 Λ)^Silver.nu
  let dR := (T.paddedMass (p++[true]) B Λ)^Silver.nu-(T.paddedMass (p++[true]) 1 Λ)^Silver.nu
  have hid : T.splitDrop p B Λ-T.splitDrop p 1 Λ=dP+(-dL)+(-dR) := by unfold splitDrop; dsimp [dP,dL,dR]; ring
  rw [hid]
  calc
    _ ≤ |dP+(-dL)|+|-dR| := abs_add_le _ _
    _ ≤ |dP|+|-dL|+|-dR| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ 3*B^Silver.nu := by simp only [abs_neg]; dsimp [dP,dL,dR]; linarith

/-- The actual gap potential changes by at most one padded-power error per
gap, independently of the signed steps inside those gaps. -/
theorem gap_potential_pad_variation (gaps : List (List ℝ)) (B Λ : ℝ) (hB : 1 ≤ B) (hΛ : 0 ≤ Λ) :
    0 ≤ massPotential (paddedGapMasses gaps B Λ)-massPotential (paddedGapMasses gaps 1 Λ) ∧
      massPotential (paddedGapMasses gaps B Λ)-massPotential (paddedGapMasses gaps 1 Λ) ≤ (gaps.length : ℝ)*B^Silver.nu := by
  induction gaps with
  | nil => simp [paddedGapMasses,massPotential]
  | cons gap rest ih =>
    have hx : 0 ≤ prefixMax gap+terminalPadding rest Λ := add_nonneg (prefixMax_nonneg _) (terminalPadding_nonnegative rest Λ hΛ)
    have hh := rpow_padding_variation (prefixMax gap+terminalPadding rest Λ) B hx hB
    have hnon := hh.1
    have hup := (abs_le.mp hh.2).2
    have hBpow : (prefixMax gap+B+terminalPadding rest Λ)^Silver.nu=
        (prefixMax gap+terminalPadding rest Λ+B)^Silver.nu := by congr 1; ring
    have h1pow : (prefixMax gap+1+terminalPadding rest Λ)^Silver.nu=
        (prefixMax gap+terminalPadding rest Λ+1)^Silver.nu := by congr 1; ring
    simp only [paddedGapMasses_head,massPotential,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [hBpow,h1pow]
    unfold massPotential at ih
    constructor <;> nlinarith [ih.1,ih.2]

theorem rank_potential_pad_variation (n K : ℕ) (h : Fin n → ℝ) (B Λ : ℝ)
    (hK : K ≤ n) (hB : 1 ≤ B) (hΛ : 0 ≤ Λ) :
    0 ≤ rankPaddedPotential n h K B Λ-rankPaddedPotential n h K 1 Λ ∧
      rankPaddedPotential n h K B Λ-rankPaddedPotential n h K 1 Λ ≤ ((K : ℝ)+1)*B^Silver.nu := by
  have hh := gap_potential_pad_variation (cutGapLists n h (rankMask n h K) []) B Λ hB hΛ
  rw [cutGapLists_length,rankMask_selected_length n K h hK] at hh
  simpa only [Nat.cast_add,Nat.cast_one,rankPaddedPotential,cutPotential,cutMasses] using hh

end
end SilverAudit.Bands
