-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.JointGoodBudgets

namespace SilverAudit.Bands
open Set
noncomputable section
set_option maxHeartbeats 3600000

theorem ScheduleTree.positivePart_vertexLogBand (T : ScheduleTree) (hT : T.Cartesian) (L H : ℝ) :
    T.positivePart.vertexLogBand L H=T.vertexLogBand L H := by
  unfold ScheduleTree.vertexLogBand
  simp only [T.positivePart_vertexPaths,T.positivePart_value_eq hT]

/-- Both full-band excess estimates apply to every actual effective
subinterval, on the original vertices and the literal positive-mass tree. -/
theorem effective_excess_budgets (xs : List ℝ) (L H B Λ W u C l r : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hLH : L ≤ H) (hBL : B<Real.exp L)
    (hl : Real.log (Real.exp L-B) ≤ l) (hr : r ≤ Real.log (Real.exp H-B))
    (hfull : FullBandEstimates xs.length (fun j => xs[j.val]) L H B Λ W u C) :
    let T := cartesianTree xs
    (∑ p ∈ T.effectiveVertexBand B l r,T.splitExcess p B Λ) ≤ C*W ∧
    (∑ p ∈ T.effectiveVertexBand B l r,T.positivePart.splitExcess p B Λ) ≤ C*W := by
  let T := cartesianTree xs
  have hT := cartesianTree_valid xs
  have hsched : T.schedule=xs := cartesianTree_schedule xs
  have hB0 : 0 ≤ B := by linarith
  have hfullT : FullBandEstimates T.schedule.length (fun j => T.schedule[j.val]) L H B Λ W u C := by
    let Q := fun ys : List ℝ => FullBandEstimates ys.length (fun j => ys[j.val]) L H B Λ W u C
    change Q T.schedule
    rw [hsched]
    exact hfull
  have hfullP : FullBandEstimates T.positivePart.schedule.length (fun j => T.positivePart.schedule[j.val]) L H B Λ W u C := by
    let Q := fun ys : List ℝ => FullBandEstimates ys.length (fun j => ys[j.val]) L H B Λ W u C
    change Q T.positivePart.schedule
    rw [T.positivePart_schedule,hsched]
    exact positive_list_array_transport xs (fun n h => FullBandEstimates n h L H B Λ W u C) hfull.positive_part
  have hsteps : ∀ p ∈ T.vertexLogBand L H,B<T.vertexValue p := by
    intro p hp
    obtain ⟨hpv,hlog⟩ := Finset.mem_filter.mp hp
    have hpos := (T.vertexValue_positive_iff hT p).mpr hpv
    exact hBL.trans_le ((Real.le_log_iff_exp_le hpos).mp hlog.1)
  have hstepsP : ∀ p ∈ T.positivePart.vertexLogBand L H,B<T.positivePart.vertexValue p := by
    intro p hp
    rw [T.positivePart_vertexLogBand hT L H] at hp
    rw [T.positivePart_value_eq hT p]
    exact hsteps p hp
  have hraw := T.band_excess_budget hT L H B Λ W u C (by linarith) hΛ hsteps hfullT
  have hrawP := T.positivePart.band_excess_budget (T.positivePart_cartesian hT) L H B Λ W u C
    (by linarith) hΛ hstepsP hfullP
  rw [T.positivePart_vertexLogBand hT L H] at hrawP
  have hsub : T.effectiveVertexBand B l r ⊆ T.vertexLogBand L H := by
    intro p hp
    obtain ⟨hpv,hpB,hlog⟩ := Finset.mem_filter.mp hp
    have hrawp := (effective_band_iff (T.vertexValue p) B L H hB0 hLH hBL).mp
      ⟨hpB,hl.trans hlog.1,hlog.2.trans hr⟩
    exact Finset.mem_filter.mpr ⟨hpv,hrawp.2⟩
  constructor
  · exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p hp hnot => T.splitExcess_nonneg p B Λ hB hΛ (hsteps p hp))).trans hraw
  · exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p hp hnot => T.positivePart.splitExcess_nonneg p B Λ hB hΛ
        (by rw [T.positivePart_value_eq hT p]; exact hsteps p hp))).trans hrawP

theorem tolerance_square_inverse (u a c A : ℝ) (hu : 0<u) :
    A/(c*(u^(-a))^2)=(A/c)*u^(2*a) := by
  have hp : (u^(-a))^2=u^(-(2*a)) := by rw [← Real.rpow_mul_natCast hu.le (-a) 2]; congr 1; ring
  rw [hp,Real.rpow_neg hu.le]
  field_simp

end
end SilverAudit.Bands
