-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.EffectiveGainFinite

namespace SilverAudit.Bands
open Silver Set
noncomputable section
set_option maxHeartbeats 3800000

theorem effective_band_weight_budget (xs : List ℝ) (L H B Λ W u C l r : ℝ)
    (hB : 0<B) (hLH : L ≤ H) (hBL : B<Real.exp L)
    (hl : Real.log (Real.exp L-B) ≤ l) (hr : r ≤ Real.log (Real.exp H-B))
    (hfull : FullBandEstimates xs.length (fun j => xs[j.val]) L H B Λ W u C) :
    (∑ p ∈ (cartesianTree xs).effectiveVertexBand B l r,(cartesianTree xs).effectiveWeight B p) ≤ C*W*u := by
  let T := cartesianTree xs
  have hT := cartesianTree_valid xs
  have hsched : T.schedule=xs := cartesianTree_schedule xs
  have hraw : (∑ p ∈ T.vertexLogBand L H,T.effectiveWeight B p) ≤ C*W*u := by
    rw [T.band_weight_eq hT L H B (fun p hp => by
      obtain ⟨hpv,hlog⟩ := Finset.mem_filter.mp hp
      have hpos := (T.vertexValue_positive_iff hT p).mpr hpv
      exact hBL.trans_le ((Real.le_log_iff_exp_le hpos).mp hlog.1))]
    let Q := fun ys : List ℝ =>
      (∑ i ∈ logRankWindow ys.length (fun j => ys[j.val]) L H,rankPaddedWeight ys.length (fun j => ys[j.val]) i.val B) ≤ C*W*u
    change Q T.schedule
    rw [hsched]
    exact hfull.1
  have hsub : T.effectiveVertexBand B l r ⊆ T.vertexLogBand L H := by
    intro p hp
    obtain ⟨hpv,hpB,hlog⟩ := Finset.mem_filter.mp hp
    have hh := (effective_band_iff (T.vertexValue p) B L H hB.le hLH hBL).mp
      ⟨hpB,hl.trans hlog.1,hlog.2.trans hr⟩
    exact Finset.mem_filter.mpr ⟨hpv,hh.2⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp hnot => T.effectiveWeight_nonneg B p)).trans hraw

/-- A fixed, explicit exponential error for every actual effective pivot
in the inner band. It also guarantees that pad one stays positive. -/
theorem band_pad_ratio (u c1 t : ℝ) (hu : 1 ≤ u) (hularge : 8*Real.log 8 ≤ u) (hc1 : c1 ≤ 1/8)
    (ht : Real.exp (u/4)-Real.exp (c1*u) ≤ t) :
    0<t ∧ Real.exp (c1*u) ≤ t/4 ∧ Real.exp (c1*u)/t ≤ 2*Real.exp (-u/8) := by
  let B := Real.exp (c1*u)
  change Real.exp (u/4)-B ≤ t at ht
  change 0<t ∧ B ≤ t/4 ∧ B/t ≤ 2*Real.exp (-u/8)
  have hB : 0<B := Real.exp_pos _
  have h8 : 8*B ≤ Real.exp (u/4) := by
    calc
      _ = Real.exp (Real.log 8+c1*u) := by rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<8)]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hc1 (by linarith : 0 ≤ u)])
  have ht0 : 0<t := by nlinarith only [h8,ht,hB]
  have hhalf : Real.exp (u/4)/2 ≤ t := by nlinarith only [h8,ht,hB]
  refine ⟨ht0,by nlinarith only [h8,ht,hB],?_⟩
  calc
    _ ≤ B/(Real.exp (u/4)/2) := div_le_div_of_nonneg_left hB.le (by positivity) hhalf
    _ = 2*Real.exp (c1*u-u/4) := by
      dsimp only [B]
      rw [Real.exp_sub]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hc1 (by linarith : 0 ≤ u)])) (by norm_num)

theorem exp_pad_times_scale (u : ℝ) : u*Real.exp (-u/8) ≤ 8 := by
  rw [show -u/8= -(u/8) by ring,Real.exp_neg,← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos (u/8))).mpr
  linarith [Real.add_one_le_exp (u/8)]

end
end SilverAudit.Bands
