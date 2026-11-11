-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.EffectiveVertexBand

namespace SilverAudit.Bands
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 4000000

/-- All signed absolute-gain estimates assembled on an actual schedule and
actual enlarged band. The finite inputs are the previously proved pointwise,
refinement-integral and scale conclusions. -/
theorem signed_absolute_band_finite (F P I : ℝ) (hF : 0 < F) (hP : 0 < P) (hI : 0 < I) :
    ∃ K > 0,∀ (xs : List ℝ) (B Λ W u L H l r : ℝ),
    2 ≤ B → 0 ≤ Λ → 0 < W → 0 < u → L ≤ H → B < Real.exp L →
    Real.log (Real.exp L-B) ≤ l → l ≤ r → r+Real.log Silver.rho ≤ Real.log (Real.exp H-B) →
    (∃ i : Fin xs.length,Real.exp H < rankedValue xs.length (fun j => xs[j.val]) i) →
    (∀ s : ℝ,0 ≤ s → ArcCost.phi s ≤ (1+F/u)*(s+B)) →
    (∀ x ∈ Icc L H,∀ N : ℕ,ThresholdPrefix xs.length (fun j => xs[j.val]) (Real.exp x) N →
      ThresholdEstimates xs.length (fun j => xs[j.val]) N (Real.exp x) B Λ W u P) →
    FullBandEstimates xs.length (fun j => xs[j.val]) L H B Λ W u P →
    (∀ a m : ℕ,a+m<xs.length →
      (∀ i : Fin xs.length,a ≤ i.val → i.val ≤ a+m →
        0 < rankedValue xs.length (fun j => xs[j.val]) i ∧
        Real.log (rankedValue xs.length (fun j => xs[j.val]) i) ∈ Icc L H) →
      WindowEstimates xs.length (fun j => xs[j.val]) a m B Λ W u P) →
    (∫ y in l+Real.log Silver.rho/4..r+Real.log Silver.rho/2,
      Real.exp (Silver.nu*y)*effectiveRefinementBudget xs.length (fun j => xs[j.val]) B Λ y) ≤ I*W →
    (∑ p ∈ (cartesianTree xs).effectiveVertexBand B l r,
      (cartesianTree xs).effectiveWeight B p*|(cartesianTree xs).splitGain p B Λ|) ≤ K*W := by
  classical
  obtain ⟨c,hc,G,hG,habsolute⟩ := cartesian_absolute_band_finite
  obtain ⟨d,hd,hshadow⟩ := cartesian_shadow_positive_set
  let η := min d (1/2)
  have hη : 0 < η := lt_min hd (by norm_num)
  have hη1 : η ≤ 1 := (min_le_right d (1/2)).trans (by norm_num)
  have hηd : η ≤ d := min_le_left _ _
  have hω : 0 < Real.log Silver.rho := Real.log_pos (by linarith [Silver.rho_bounds.1])
  let M := shadowMass Silver.nu (Real.log Silver.rho/4) (Real.log Silver.rho/2)
  have hM : 0 < M := shadowMass_positive _ _ _ Silver.nu_positive (by linarith)
  let Q := I/M+2*F*P
  let K := 2*(Q+G*(3*(P/(c*η^2))+2+P))+P
  have hK : 0 < K := by dsimp [K,Q]; positivity
  refine ⟨K,hK,fun xs B Λ W u L H l r hB hΛ hW hu hLH hBL hl hlr hr hpeak hphi hpoint hfull hwindow hrefine => ?_⟩
  let T := cartesianTree xs
  have hT := cartesianTree_valid xs
  let iL := Real.log (B+Real.exp l)
  let iH := Real.log (B+Real.exp r)
  let S := T.vertexLogBand iL iH
  let good := T.goodParentVertices S B Λ η
  have hBp : 0 < B := by linarith
  have hhr : r ≤ Real.log (Real.exp H-B) := by linarith
  have hiL := effective_threshold_in_band B L H l hBp.le hLH hBL ⟨hl,(hlr.trans hhr)⟩
  have hiH := effective_threshold_in_band B L H r hBp.le hLH hBL ⟨hl.trans hlr,hhr⟩
  have heqS : T.effectiveVertexBand B l r=S := T.effectiveVertexBand_eq_raw hT B l r hBp.le hlr
  have hSP : S ⊆ T.vertexLogBand L H := T.vertexLogBand_mono iL iH L H hiL.1 hiH.2
  have hsteps : ∀ p ∈ T.vertexLogBand L H,B < T.vertexValue p := by
    intro p hp
    have hh := Finset.mem_filter.mp hp
    have hpos := (T.vertexValue_positive_iff hT p).mpr hh.1
    exact hBL.trans_le ((Real.le_log_iff_exp_le hpos).mp hh.2.1)
  have hstepsS : ∀ p ∈ S,B < T.vertexValue p := fun p hp => hsteps p (hSP hp)
  have hfullT : FullBandEstimates T.schedule.length (fun j => T.schedule[j.val]) L H B Λ W u P := by
    exact Eq.mp (congrArg (fun ys : List ℝ => FullBandEstimates ys.length
      (fun j => ys[j.val]) L H B Λ W u P) (cartesianTree_schedule xs).symm) hfull
  have hE := T.band_excess_budget hT L H B Λ W u P hBp hΛ hsteps hfullT
  have hWeights : (∑ p ∈ T.vertexLogBand L H,T.effectiveWeight B p) ≤ P*W*u := by
    rw [T.band_weight_eq hT L H B hsteps]
    exact hfullT.1
  have hgoodS : good ⊆ S := Finset.filter_subset _ _
  have hgoodP : good ⊆ T.vertexLogBand L H := fun p hp => hSP (hgoodS hp)
  have hgoodW : (∑ p ∈ good,T.effectiveWeight B p) ≤ P*W*u := by
    exact (Finset.sum_le_sum_of_subset_of_nonneg hgoodP (fun p hp hnot => T.effectiveWeight_nonneg B p)).trans hWeights
  have hgoodData : ∀ v ∈ good,T.IsGood v B Λ η ∧ ∃ p : List Bool,∃ b : Bool,v=p++[b] ∧ T.IsGood p B Λ η :=
    fun v hv => (Finset.mem_filter.mp hv).2
  have hgoodLogs : ∀ v ∈ good,Real.log (T.vertexValue v-B) ∈ Icc l r := by
    intro v hv
    have hs := hgoodS hv
    rw [← heqS] at hs
    exact (Finset.mem_filter.mp hs).2.2
  have hQ := hshadow xs good B Λ η F u W I P l r hB hΛ hη.le hηd hF.le hu hlr
    hgoodData hgoodLogs hphi hgoodW hrefine
  have hsourceGain := windowEstimates_full_gain xs.length (fun j => xs[j.val]) iL iH B Λ W u P
    (mul_nonneg hP.le hW.le) (by
      intro a m ham hband
      apply hwindow a m ham
      intro i hi hj
      have hh := hband i hi hj
      exact ⟨hh.1,hiL.1.trans hh.2.1,hh.2.2.trans hiH.2⟩)
  have hSigned : |∑ p ∈ S,T.effectiveWeight B p*T.splitGain p B Λ| ≤ P*W := by
    rw [T.band_gain_eq hT iL iH B Λ hBp hΛ hstepsS]
    exact Eq.mp (congrArg (fun ys : List ℝ =>
      |∑ i ∈ logRankWindow ys.length (fun j => ys[j.val]) iL iH,
        rankPaddedWeight ys.length (fun j => ys[j.val]) i.val B*
          rankPaddedGain ys.length (fun j => ys[j.val]) i.val B Λ| ≤ P*W)
      (cartesianTree_schedule xs).symm) hsourceGain.1
  let N := strictRankCount xs.length (fun j => xs[j.val]) (Real.exp H)
  have hCount := hpoint H ⟨hLH,le_rfl⟩ N (strictRankCount_prefix _ _ _)
  have hN : 1 ≤ N := by
    obtain ⟨i,hi⟩ := hpeak
    have hh := (strictRankCount_lt_iff xs.length (fun j => xs[j.val]) (Real.exp H) i).mpr hi
    change i.val<N at hh
    omega
  have hBH : B < Real.exp H := hBL.trans_le (Real.exp_le_exp.mpr hLH)
  let yH := Real.log (Real.exp H-B)
  have hθH : B+Real.exp yH=Real.exp H := by dsimp [yH]; rw [Real.exp_log (sub_pos.mpr hBH)]; ring
  have hFront := cartesian_frontier_budget xs B yH W hBp.le
    (by simpa only [hθH] using hN) (by simpa only [hθH] using hCount.1)
  rw [hθH] at hFront
  have hb := habsolute T iL iH L H B Λ η (P*W) (2*W) (Q*W) (P*W)
    hT hiL.1 hiH.2 hB hΛ hη hη1 hsteps hE hFront hQ hSigned
  have hid : 2*(Q*W+G*(3*(P*W/(c*η^2))+2*W+P*W))+P*W=K*W := by dsimp [K]; ring
  rw [hid] at hb
  rw [heqS]
  exact hb

end
end SilverAudit.Bands
