-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RankJumpRepresentation

namespace SilverAudit.Bands
open Set
noncomputable section
set_option maxHeartbeats 2200000

/-- The source pointwise estimates in the effective coordinate, already
multiplied by the density used by the integral lemma. -/
theorem effective_threshold_estimates (n K : ℕ) (h : Fin n → ℝ) (B Λ W u C y : ℝ)
    (hB : 0 ≤ B) (hu : 0 < u) (hC : 0 ≤ C) (hK : 1 ≤ K)
    (hh : ThresholdEstimates n h K (B+Real.exp y) B Λ W u C) :
    -(2*C*W/u) ≤ Real.exp (Silver.nu*y)*(rankPaddedLog n h K B Λ-Real.log Λ) ∧
    Real.exp (Silver.nu*y)*(rankPaddedLog n h K B Λ-Real.log Λ) ≤ C*W ∧
    -(2*C*W/u) ≤ Real.exp (Silver.nu*y)*(rankPaddedLog n (fun i => max (h i) 0) K B Λ-Real.log Λ) ∧
    Real.exp (Silver.nu*y)*(rankPaddedLog n (fun i => max (h i) 0) K B Λ-Real.log Λ) ≤ C*W := by
  let θ := B+Real.exp y
  let v := Real.exp (Silver.nu*y)
  have hθ : 0 < θ := by dsimp [θ]; linarith [Real.exp_pos y]
  have hv : 0 < v := Real.exp_pos _
  have hpower : v ≤ θ^Silver.nu := by
    dsimp only [v]
    rw [mul_comm Silver.nu y,Real.exp_mul]
    exact Real.rpow_le_rpow (Real.exp_nonneg _) (by dsimp [θ]; linarith) Silver.nu_positive.le
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hbase : θ^Silver.nu ≤ W := by
    have hp := Real.rpow_nonneg hθ.le Silver.nu
    have hm := mul_le_mul_of_nonneg_right hK1 hp
    linarith [hh.1]
  have hW : 0 ≤ W := (Real.rpow_nonneg hθ.le _).trans hbase
  have hcount : v*((K : ℝ)+1) ≤ 2*W := by
    have hm := mul_le_mul_of_nonneg_right hpower (Nat.cast_nonneg K (α := ℝ))
    have hvW := hpower.trans hbase
    linarith [hh.1]
  have hupperFactor : v*θ^(-Silver.nu) ≤ 1 := by
    rw [Real.rpow_neg hθ.le,← div_eq_mul_inv]
    exact (div_le_one (Real.rpow_pos_of_pos hθ _)).mpr hpower
  have hCW := mul_nonneg hC hW
  have hupper (L : ℝ) (hL : L ≤ C*W*θ^(-Silver.nu)) : v*L ≤ C*W := by
    have hm := mul_le_mul_of_nonneg_left hL hv.le
    have hf := mul_le_mul_of_nonneg_left hupperFactor hCW
    nlinarith
  have hlower (L : ℝ) (hL : -(C/u)*((K : ℝ)+1) ≤ L) : -(2*C*W/u) ≤ v*L := by
    have hm := mul_le_mul_of_nonneg_left hL hv.le
    have hc := mul_le_mul_of_nonneg_left hcount (div_nonneg hC hu.le)
    have hid : (C/u)*(2*W)=2*C*W/u := by ring
    rw [hid] at hc
    nlinarith
  exact ⟨hlower _ hh.2.2.2.1.1,hupper _ hh.2.2.2.1.2,
    hlower _ hh.2.2.2.2.2.1,hupper _ hh.2.2.2.2.2.2⟩

end
end SilverAudit.Bands
