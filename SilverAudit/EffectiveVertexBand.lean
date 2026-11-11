-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CartesianShadowSet

namespace SilverAudit.Bands
open Set
noncomputable section
set_option maxHeartbeats 2800000

def ScheduleTree.effectiveVertexBand (T : ScheduleTree) (B l r : ℝ) : Finset (List Bool) :=
  T.vertexPaths.filter (fun p => B < T.vertexValue p ∧ Real.log (T.vertexValue p-B) ∈ Icc l r)

theorem ScheduleTree.effectiveVertexBand_eq_raw (T : ScheduleTree) (hT : T.Cartesian) (B l r : ℝ)
    (hB : 0 ≤ B) (hlr : l ≤ r) :
    T.effectiveVertexBand B l r=T.vertexLogBand (Real.log (B+Real.exp l)) (Real.log (B+Real.exp r)) := by
  classical
  have hlpos : 0 < B+Real.exp l := by linarith [Real.exp_pos l]
  have hrpos : 0 < B+Real.exp r := by linarith [Real.exp_pos r]
  have hLH : Real.log (B+Real.exp l) ≤ Real.log (B+Real.exp r) :=
    Real.log_le_log hlpos (add_le_add le_rfl (Real.exp_le_exp.mpr hlr))
  have hBL : B < Real.exp (Real.log (B+Real.exp l)) := by rw [Real.exp_log hlpos]; linarith [Real.exp_pos l]
  ext p
  simp only [effectiveVertexBand,vertexLogBand,Finset.mem_filter]
  apply and_congr_right
  intro hp
  have hpPos := (T.vertexValue_positive_iff hT p).mpr hp
  have hh := effective_band_iff (T.vertexValue p) B (Real.log (B+Real.exp l)) (Real.log (B+Real.exp r)) hB hLH hBL
  simpa only [Real.exp_log hlpos,Real.exp_log hrpos,add_sub_cancel_left,Real.log_exp,hpPos,true_and] using hh

theorem ScheduleTree.band_weight_eq (T : ScheduleTree) (hT : T.Cartesian) (L H B : ℝ)
    (hstep : ∀ p ∈ T.vertexLogBand L H,B < T.vertexValue p) :
    (∑ p ∈ T.vertexLogBand L H,T.effectiveWeight B p)=
      ∑ i ∈ logRankWindow T.schedule.length (fun j => T.schedule[j.val]) L H,
        rankPaddedWeight T.schedule.length (fun j => T.schedule[j.val]) i.val B := by
  rw [← T.sum_vertexLogBand_rank hT L H (fun K =>
    rankPaddedWeight T.schedule.length (fun j => T.schedule[j.val]) K B)]
  apply Finset.sum_congr rfl
  intro p hp
  exact (T.ranked_weight hT p (Finset.mem_filter.mp hp).1 B (hstep p hp)).symm

end
end SilverAudit.Bands
