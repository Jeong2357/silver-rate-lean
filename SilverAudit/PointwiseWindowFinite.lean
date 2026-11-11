-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.WindowDriftBound

namespace SilverAudit.Bands
open Capacity SignedIntervals Set
noncomputable section
set_option maxHeartbeats 2400000

/-- Uniform finite window budgets for actual signed and positive-mass
ranked insertions. Every pointwise input is derived from the actual mixed
bound and the actual logarithmic threshold window. -/
theorem pointwise_window_budgets (F M : ℝ) (hF : 0 < F) (hM : 0 ≤ M) :
    ∃ K : ℝ,0 < K ∧ ∀ (n r a m : ℕ) (h : Fin n → ℝ) (B Λ W u L H : ℝ),
      r<a → a+m<n → 2 ≤ B → 0 < W → 1 ≤ u → Λ^Silver.nu ≤ W →
      L ≤ H → H-L ≤ M*u →
      (∀ i : Fin n,r ≤ i.val → ((i.val : ℝ)+1)*(rankedValue n h i)^Silver.nu ≤ W) →
      (∀ i : Fin n,a ≤ i.val → i.val ≤ a+m →
        2*B ≤ rankedValue n h i ∧ rankedValue n h i ≤ Λ ∧ Real.log (rankedValue n h i-B) ∈ Icc L H) →
      (∀ s : ℝ,0 ≤ s → ArcCost.phi s ≤ (1+F/u)*(s+B)) →
      Problem.worstCase (List.ofFn h) ≤ ENNReal.ofReal (1/(2*Λ)) →
      (∑ j ∈ Finset.range (m+1),rankPaddedWeight n h (a+j) B) ≤ K*W*u ∧
      (∑ j ∈ Finset.range (m+1),rankPaddedExcess n h (a+j) B Λ) ≤ K*W ∧
      |∑ j ∈ Finset.range (m+1),rankPaddedWeight n h (a+j) B*rankPaddedGain n h (a+j) B Λ| ≤ K*W ∧
      (∑ j ∈ Finset.range (m+1),rankPaddedExcess n (fun i => max (h i) 0) (a+j) B Λ) ≤ K*W ∧
      |∑ j ∈ Finset.range (m+1),rankPaddedWeight n (fun i => max (h i) 0) (a+j) B*
        rankPaddedGain n (fun i => max (h i) 0) (a+j) B Λ| ≤ K*W := by
  obtain ⟨P,hP,hstates⟩ := window_state_bounds
  let G := 2*(2+Problem.silverExponent/(Problem.silverExponent-1))+2
  have hG : 0 < G := by have := silverExponent_gt_one; dsimp [G]; positivity
  let V := Real.exp Silver.nu*(M+1)
  have hV : 0 < V := mul_pos (Real.exp_pos _) (by linarith)
  let C := 1+F+P+G+V
  have hC1 : 1 ≤ C := by dsimp [C]; linarith
  have hFC : F ≤ C := by dsimp [C]; linarith
  have hPC : P ≤ C := by dsimp [C]; linarith
  have hGC : G ≤ C := by dsimp [C]; linarith
  have hVC : V ≤ C := by dsimp [C]; linarith
  obtain ⟨K,hK,hbudgets⟩ := scaled_actual_window_budget C hC1
  let T := K+V+1
  have hT : 0 < T := by dsimp [T]; linarith
  have hKT : K ≤ T := by dsimp [T]; linarith
  have hVT : V ≤ T := by dsimp [T]; linarith
  refine ⟨T,hT,fun n r a m h B Λ W u L H hra ham hB hW hu hterminal hLH hwidth henv hband hphi herror => ?_⟩
  have hup : 0 < u := by linarith
  have hBp : 0 < B := by linarith
  have ha : a<n := by omega
  have hfirstBand := hband ⟨a,ha⟩ le_rfl (by change a ≤ a+m; omega)
  have hlastBand := hband ⟨a+m,ham⟩ (by change a ≤ a+m; omega) le_rfl
  have hlast : B < rankedValue n h ⟨a+m,ham⟩ := by linarith [hlastBand.1]
  have hΛ : 0 ≤ Λ := by linarith [hfirstBand.1,hfirstBand.2.1]
  have hstate := hstates n r a m h B Λ W (F/u) hra ham hB hW hterminal henv
    (fun i hi hj => ⟨(hband i hi hj).1,(hband i hi hj).2.1⟩) (div_nonneg hF.le hup.le) hphi herror
  have hfloor : ∀ j : ℕ,1 ≤ j → j ≤ m+1 →
      -(C/u)*((a+j : ℕ)+1 : ℕ) ≤ rankPaddedLog n h (a+j) B Λ-Real.log Λ := by
    intro j hj hjm
    have hh := (hstate j hj hjm).2.1
    have hscale := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hFC hup.le) (Nat.cast_nonneg (a+j+1) (α := ℝ))
    linarith
  have hfloorPos : ∀ j : ℕ,1 ≤ j → j ≤ m+1 →
      -(C/u)*((a+j : ℕ)+1 : ℕ) ≤ rankPaddedLog n (fun i => max (h i) 0) (a+j) B Λ-Real.log Λ := by
    intro j hj hjm
    have hh := (hstate j hj hjm).2.2.2
    have hscale := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hFC hup.le) (Nat.cast_nonneg (a+j+1) (α := ℝ))
    linarith
  have hfirst := starting_weighted_log_bound n r a h B Λ W ha hra hBp.le hBp
    (by linarith [hfirstBand.1]) (by linarith [hfirstBand.1]) hfirstBand.2.1 hW henv
  have henvPos : ∀ i : Fin n,r ≤ i.val → ((i.val : ℝ)+1)*(rankedValue n (fun j => max (h j) 0) i)^Silver.nu ≤ W := by
    simpa only [rankedValue_positive_part] using henv
  have hfirstPos := starting_weighted_log_bound n r a (fun i => max (h i) 0) B Λ W ha hra hBp.le hBp
    (by simpa only [rankedValue_positive_part] using (show 2 < rankedValue n h ⟨a,ha⟩ by linarith [hfirstBand.1]))
    (by simpa only [rankedValue_positive_part] using (show B ≤ rankedValue n h ⟨a,ha⟩/2 by linarith [hfirstBand.1]))
    (by simpa only [rankedValue_positive_part] using hfirstBand.2.1) hW henvPos
  have hGCW := mul_le_mul_of_nonneg_right hGC hW.le
  have hfirstC : rankPaddedWeight n h a B*(rankPaddedLog n h a B Λ-Real.log Λ) ≤ C*W := hfirst.trans hGCW
  have hfirstPosC : rankPaddedWeight n (fun i => max (h i) 0) a B*
      (rankPaddedLog n (fun i => max (h i) 0) a B Λ-Real.log Λ) ≤ C*W := hfirstPos.trans hGCW
  have hd := actual_window_drift n r a m h B L H W M u ham hra hBp.le hW.le hM hu hLH hwidth henv (by
    intro i hi hj
    have hb := hband i hi hj
    exact ⟨by linarith [hb.1],hb.2.2⟩)
  have hVCWu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hVC hW.le) hup.le
  have hdrift : ((a : ℝ)+2)*rankPaddedWeight n h a B+
      (∑ j ∈ Finset.range m,rankPaddedWeight n h (a+j+1) B) ≤ 2*W+C*W*u := by
    have hh := hd.2
    dsimp only [V] at hVCWu
    linarith
  have hdriftPos : ((a : ℝ)+2)*rankPaddedWeight n (fun i => max (h i) 0) a B+
      (∑ j ∈ Finset.range m,rankPaddedWeight n (fun i => max (h i) 0) (a+j+1) B) ≤ 2*W+C*W*u := by
    simpa only [rankPaddedWeight_positive_part] using hdrift
  have hPCW := mul_le_mul_of_nonneg_right hPC hW.le
  have hPend := ((hstate (m+1) (by omega) le_rfl).1).trans hPCW
  have hPendPos := ((hstate (m+1) (by omega) le_rfl).2.2.1).trans hPCW
  have hbudget := hbudgets n a m h B Λ W u ham hB hΛ hW.le hu hlast hfloor hfirstC hdrift hPend
  have hlastPos : B < rankedValue n (fun i => max (h i) 0) ⟨a+m,ham⟩ := by simpa only [rankedValue_positive_part] using hlast
  have hbudgetPos := hbudgets n a m (fun i => max (h i) 0) B Λ W u ham hB hΛ hW.le hu hlastPos hfloorPos hfirstPosC hdriftPos hPendPos
  have hKTW := mul_le_mul_of_nonneg_right hKT hW.le
  have hVTWu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hVT hW.le) hup.le
  refine ⟨?_,hbudget.1.trans hKTW,hbudget.2.trans hKTW,hbudgetPos.1.trans hKTW,hbudgetPos.2.trans hKTW⟩
  exact hd.1.trans hVTWu

end
end SilverAudit.Bands
