-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.PotentialPadVariation

namespace SilverAudit.Bands
open Silver
noncomputable section
set_option maxHeartbeats 3200000

/-- A threshold cut inside the proved rank plateau has positive actual
potential. The pointwise logarithmic floor pays the scalar-energy error. -/
theorem threshold_initial_power (n K : ℕ) (h : Fin n → ℝ) (B Λ C u κ W : ℝ)
    (hK : K<n) (hB : 2 ≤ B) (hΛ : 0 < Λ) (hu : 0 < u)
    (hhalf : 2*B ≤ rankedValue n h ⟨K,hK⟩)
    (hstepΛ : rankedValue n h ⟨K,hK⟩ ≤ Λ)
    (hfloor : -(C/u)*((K : ℝ)+1) ≤ rankPaddedLog n h K B Λ-Real.log Λ)
    (hsmall : 4*coefficient*C ≤ minimum*u)
    (hplateau : κ*W ≤ ((K : ℝ)+1)*(rankedValue n h ⟨K,hK⟩)^nu) :
    (minimum*κ/(4*(2:ℝ)^nu))*W ≤ rankPaddedPotential n h K B Λ := by
  let a := rankedValue n h ⟨K,hK⟩
  let w := rankPaddedWeight n h K B
  let N : ℝ := (K : ℝ)+1
  have ha : 0 ≤ a := rankedValue_nonnegative n h _
  have ht : B < a := by dsimp [a]; linarith
  have hw : 0 ≤ w := by
    unfold w rankPaddedWeight
    rw [rankAt,dif_pos hK]
    exact Real.rpow_nonneg (sub_nonneg.mpr ht.le) _
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hlog : Real.log (rankedValue n h ⟨K,hK⟩/Λ) ≤ (0:ℝ)*((K : ℝ)+1) := by
    simpa only [zero_mul] using Real.log_nonpos (div_nonneg ha hΛ.le) ((div_le_one hΛ).mpr hstepΛ)
  have he := actual_rank_initial_energy n K h B Λ 0 hK hB hΛ ht hlog (by nlinarith [minimum_positive])
  have hf := mul_le_mul_of_nonneg_left hfloor (mul_nonneg coefficient_positive.le hw)
  have hCs : coefficient*C/u ≤ minimum/4 := (div_le_iff₀ hu).mpr (by nlinarith)
  have herr := mul_le_mul_of_nonneg_right hCs (mul_nonneg hN hw)
  have hneg : -(minimum/4)*N*w ≤ coefficient*w*(-(C/u)*N) := by
    calc
      _ = -(minimum/4*(N*w)) := by ring
      _ ≤ -(coefficient*C/u*(N*w)) := neg_le_neg herr
      _ = _ := by ring
  have hP : (minimum/4)*N*w ≤ rankPaddedPotential n h K B Λ := by
    change (minimum/2)*N*w ≤ rankPaddedPotential n h K B Λ-
      coefficient*w*(rankPaddedLog n h K B Λ-Real.log Λ) at he
    change coefficient*w*(-(C/u)*N) ≤ coefficient*w*(rankPaddedLog n h K B Λ-Real.log Λ) at hf
    linarith only [he, hneg.trans hf]
  have hpow : a^nu/(2:ℝ)^nu ≤ (a-B)^nu := by
    have hh := Real.rpow_le_rpow (div_nonneg ha (by norm_num))
      (show a/2 ≤ a-B by dsimp [a]; linarith) nu_positive.le
    rwa [Real.div_rpow ha (by norm_num)] at hh
  have htwo : 0 < (2:ℝ)^nu := Real.rpow_pos_of_pos (by norm_num) _
  have hm := mul_le_mul_of_nonneg_left hpow hN
  have hd := div_le_div_of_nonneg_right hplateau htwo.le
  have hwlower : (κ/(2:ℝ)^nu)*W ≤ N*w := by
    unfold w rankPaddedWeight
    rw [rankAt,dif_pos hK]
    change κ*W ≤ N*a^nu at hplateau
    change κ*W/(2:ℝ)^nu ≤ N*a^nu/(2:ℝ)^nu at hd
    change (κ/(2:ℝ)^nu)*W ≤ N*(a-B)^nu
    calc
      _ = κ*W/(2:ℝ)^nu := by ring
      _ ≤ N*a^nu/(2:ℝ)^nu := hd
      _ = N*(a^nu/(2:ℝ)^nu) := by ring
      _ ≤ _ := hm
  calc
    _ = (minimum/4)*((κ/(2:ℝ)^nu)*W) := by ring
    _ ≤ (minimum/4)*(N*w) := mul_le_mul_of_nonneg_left hwlower (div_nonneg minimum_positive.le (by norm_num))
    _ ≤ rankPaddedPotential n h K B Λ := by nlinarith

end
end SilverAudit.Bands
