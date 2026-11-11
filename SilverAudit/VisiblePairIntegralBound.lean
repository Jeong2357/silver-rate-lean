-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.VisiblePairIntegrability

namespace SilverAudit.Tiles
open Bands SignedIntervals Capacity MeasureTheory Set
noncomputable section
set_option maxHeartbeats 6200000

/-- The score construction's density integrand is controlled by the
existing logarithmic cut budget and pointwise count envelope. -/
theorem visible_pair_integral_bound (xs : List ℝ) (Outer A : Finset (List Bool))
    (u B Λ η L C cstar F P W M l r : ℝ) (hu : 0<u) (hF : 0 ≤ F) (hW : 0 ≤ W) (hlr : l ≤ r)
    (hwidth : r-l ≤ M*u)
    (hpoint : ∀ y ∈ Icc l r,
      adjacentPositiveScore (VisibleTilePair (cartesianTree xs) Outer A u B Λ η L y)
        (pairScore (cartesianTree xs) u Λ C cstar) (cutBlocks (cartesianTree xs) (B+Real.exp y)) ≤
        4*max (effectiveRankLog xs.length (fun i => xs[i.val]) B Λ y-Real.log Λ) 0+
          4*(F/u)*((effectiveRankCount xs.length (fun i => xs[i.val]) B y : ℝ)+1))
    (hcount : ∀ y ∈ Icc l r,Real.exp (Silver.nu*y)*
      ((effectiveRankCount xs.length (fun i => xs[i.val]) B y : ℝ)+1) ≤ 2*W)
    (hlog : (∫ y in l..r,Real.exp (Silver.nu*y)*
      max (effectiveRankLog xs.length (fun i => xs[i.val]) B Λ y-Real.log Λ) 0) ≤ P*W) :
    (∫ y in l..r,Real.exp (Silver.nu*y)*
      adjacentPositiveScore (VisibleTilePair (cartesianTree xs) Outer A u B Λ η L y)
        (pairScore (cartesianTree xs) u Λ C cstar) (cutBlocks (cartesianTree xs) (B+Real.exp y))) ≤
      (4*P+8*F*M)*W := by
  have hi := visible_pair_score_integrable (cartesianTree xs) Outer A u B Λ η L C cstar l r
  have hj := weighted_effectiveLogPositive_integrable xs.length (fun i => xs[i.val]) B Λ l r
  have hj4 := hj.const_mul (4:ℝ)
  have hc : IntervalIntegrable (fun _ : ℝ => 8*F*W/u) volume l r := intervalIntegrable_const
  have hb : (∫ y in l..r,Real.exp (Silver.nu*y)*
      adjacentPositiveScore (VisibleTilePair (cartesianTree xs) Outer A u B Λ η L y)
        (pairScore (cartesianTree xs) u Λ C cstar) (cutBlocks (cartesianTree xs) (B+Real.exp y))) ≤
      ∫ y in l..r,(4*(Real.exp (Silver.nu*y)*max
        (effectiveRankLog xs.length (fun i => xs[i.val]) B Λ y-Real.log Λ) 0)+8*F*W/u) := by
    apply intervalIntegral.integral_mono_on hlr hi (hj4.add hc)
    intro y hy
    have h1 := mul_le_mul_of_nonneg_left (hpoint y hy) (Real.exp_pos (Silver.nu*y)).le
    have h2 := mul_le_mul_of_nonneg_left (hcount y hy) (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (div_nonneg hF hu.le))
    rw [show 8*F*W/u=(4*(F/u))*(2*W) by ring]
    nlinarith only [h1,h2]
  rw [intervalIntegral.integral_add hj4 hc,intervalIntegral.integral_const_mul,intervalIntegral.integral_const] at hb
  have hwide := mul_le_mul_of_nonneg_right hwidth (div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hF) hW) hu.le)
  have hid : (M*u)*(8*F*W/u)=8*F*M*W := by field_simp <;> ring
  rw [hid] at hwide
  simp only [smul_eq_mul] at hb
  nlinarith only [hb,hwide,hlog]

theorem band_cut_count_density (xs : List ℝ) (B Λ W u ξ C y : ℝ)
    (hu : 0<u) (hξ : 0<ξ) (hB : 0 ≤ B) (hBL : B<Real.exp (u/8))
    (hb : BandBudgetAt xs B Λ W u ξ C)
    (hpeak : ∃ i : Fin xs.length,Real.exp ((1+3*ξ)*u)<rankedValue xs.length (fun j => xs[j.val]) i)
    (hy : y ∈ Icc (Real.log (Real.exp (u/8)-B)) (Real.log (Real.exp ((1+3*ξ)*u)-B))) :
    Real.exp (Silver.nu*y)*((effectiveRankCount xs.length (fun i => xs[i.val]) B y : ℝ)+1) ≤ 2*W := by
  let n := xs.length
  let h : Fin n → ℝ := fun i => xs[i.val]
  let θ := B+Real.exp y
  have hθ : 0<θ := by dsimp only [θ]; linarith [Real.exp_pos y]
  have hx := effective_threshold_in_band B (u/8) ((1+3*ξ)*u) y hB (by nlinarith) hBL hy
  have heθ : Real.exp (Real.log θ)=θ := Real.exp_log hθ
  have hcut := hb.threshold (Real.log θ) hx (strictRankCount n h θ)
    (by rw [heθ]; exact strictRankCount_prefix n h θ)
  rw [heθ] at hcut
  have hK : 1 ≤ strictRankCount n h θ := by
    obtain ⟨i,hi⟩ := hpeak
    have hθH : θ ≤ Real.exp ((1+3*ξ)*u) := (Real.log_le_iff_le_exp hθ).mp hx.2
    have hiK := (strictRankCount_lt_iff n h θ i).mpr (hθH.trans_lt hi)
    omega
  exact effective_count_weight_bound n _ B W y hB hK hcut.1

end
end SilverAudit.Tiles
