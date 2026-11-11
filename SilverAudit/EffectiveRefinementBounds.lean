-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ThresholdStateIntegral

namespace SilverAudit.Bands
open Set MeasureTheory Capacity
noncomputable section
set_option maxHeartbeats 2600000

theorem effective_refinement_band_bounds (n : ℕ) (h : Fin n → ℝ) (B Λ W u F C L H : ℝ)
    (hB : 2 ≤ B) (hΛ : 2 ≤ Λ) (hu : 0 < u) (hF : 0 ≤ F) (hLH : L ≤ H)
    (hBL : B < Real.exp L) (hpeak : ∃ i : Fin n,Real.exp H < rankedValue n h i)
    (hpoint : ∀ x ∈ Icc L H,∀ K : ℕ,ThresholdPrefix n h (Real.exp x) K →
      ThresholdEstimates n h K (Real.exp x) B Λ W u C)
    (hphi : ∀ v : ℝ,0 ≤ v → ArcCost.phi v ≤ (1+F/u)*(v+B))
    (herror : Problem.worstCase (List.ofFn h) ≤ ENNReal.ofReal (1/(2*Λ))) :
    ∀ y ∈ Icc (Real.log (Real.exp L-B)) (Real.log (Real.exp H-B)),
      effectiveRefinementBudget n h B Λ y ≤ effectiveRankLog n h B Λ y-Real.log Λ+
        (F/u)*((effectiveRankCount n h B y : ℝ)+1) ∧
      Real.exp (Silver.nu*y)*effectiveRefinementBudget n h B Λ y ≤
        Real.exp (Silver.nu*y)*max (effectiveRankLog n h B Λ y-Real.log Λ) 0+2*F*W/u := by
  intro y hy
  let θ := B+Real.exp y
  let K := strictRankCount n h θ
  have hBp : 0 ≤ B := by linarith
  have hθ : 0 < θ := by dsimp [θ]; linarith [Real.exp_pos y]
  have hx := effective_threshold_in_band B L H y hBp hLH hBL hy
  have hT := strictRankCount_prefix n h θ
  have hcount := hpoint (Real.log θ) hx K (by rw [Real.exp_log hθ]; exact hT)
  rw [Real.exp_log hθ] at hcount
  have hK : 1 ≤ K := by
    obtain ⟨i,hi⟩ := hpeak
    have hθH : θ ≤ Real.exp H := (Real.log_le_iff_le_exp hθ).mp hx.2
    have hiK := (strictRankCount_lt_iff n h θ i).mpr (hθH.trans_lt hi)
    change i.val<K at hiK
    omega
  have hb := rank_refinement_budget n K h θ B Λ (F/u) hB
    (by dsimp [θ]; linarith [Real.exp_pos y]) hΛ (div_nonneg hF hu.le) hT hphi herror
  have hw := effective_count_weight_bound n K B W y hBp hK hcount.1
  have hweight := mul_le_mul_of_nonneg_left hb (Real.exp_nonneg (Silver.nu*y))
  have hscale := mul_le_mul_of_nonneg_left hw (div_nonneg hF hu.le)
  have hmax := mul_le_mul_of_nonneg_left
    (le_max_left (rankPaddedLog n h K B Λ-Real.log Λ) 0) (Real.exp_nonneg (Silver.nu*y))
  have hid : (F/u)*(2*W)=2*F*W/u := by ring
  rw [hid] at hscale
  exact ⟨hb,by dsimp only [effectiveRefinementBudget,effectiveRankLog,effectiveRankCount,θ,K] at *; nlinarith⟩

theorem refinement_integral_finite (n : ℕ) (h : Fin n → ℝ) (B Λ l r u W F I M : ℝ)
    (hlr : l ≤ r) (hu : 0 < u) (hF : 0 ≤ F) (hW : 0 ≤ W) (hwidth : r-l ≤ M*u)
    (hpositive : (∫ y in l..r,Real.exp (Silver.nu*y)*max
      (effectiveRankLog n h B Λ y-Real.log Λ) 0) ≤ I*W)
    (hpoint : ∀ y ∈ Icc l r,
      Real.exp (Silver.nu*y)*effectiveRefinementBudget n h B Λ y ≤
        Real.exp (Silver.nu*y)*max (effectiveRankLog n h B Λ y-Real.log Λ) 0+2*F*W/u) :
    (∫ y in l..r,Real.exp (Silver.nu*y)*effectiveRefinementBudget n h B Λ y) ≤ (I+2*F*M)*W := by
  have hbudget : IntervalIntegrable (fun y => Real.exp (Silver.nu*y)*effectiveRefinementBudget n h B Λ y) volume l r :=
    weighted_thresholdState_integrable n h B l r (fun K => rankRefinementBudget n h K B Λ)
  have hpi := weighted_effectiveLogPositive_integrable n h B Λ l r
  have hconst : IntervalIntegrable (fun _ : ℝ => 2*F*W/u) volume l r := intervalIntegrable_const
  have hc := intervalIntegral.integral_mono_on hlr hbudget (hpi.add hconst) hpoint
  rw [intervalIntegral.integral_add hpi hconst,intervalIntegral.integral_const] at hc
  have hw := mul_le_mul_of_nonneg_left hwidth (div_nonneg (by positivity : 0 ≤ 2*F*W) hu.le)
  have hid : 2*F*W/u*(M*u)=2*F*M*W := by field_simp <;> ring
  rw [hid] at hw
  simp only [smul_eq_mul] at hc
  nlinarith

end
end SilverAudit.Bands
