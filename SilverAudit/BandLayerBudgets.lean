-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.StructuralWeightFinite

namespace SilverAudit.Bands
open Set
noncomputable section
set_option maxHeartbeats 4200000

/-- Pointwise cut counts control both the upper frontier and every fixed
bottom layer of an actual band. The larger effective band supplies enough
room to lower the counting threshold and include all endpoint ties. -/
theorem band_layer_budgets (xs : List ℝ) (u ξ c1 Λ W C l r : ℝ)
    (hu : 1 ≤ u) (hularge : 8*Real.log 2 ≤ u) (hξ : 0 ≤ ξ) (hc1 : c1<1/16)
    (hbud : BandBudgetAt xs (Real.exp (c1*u)) Λ W u ξ C)
    (hl : Real.log (Real.exp (u/4)-Real.exp (c1*u)) ≤ l) (hlr : l ≤ r)
    (hr : r ≤ Real.log (Real.exp ((1+2*ξ)*u)-Real.exp (c1*u)))
    (hK : 1 ≤ strictRankCount xs.length (fun j => xs[j.val]) (Real.exp (c1*u)+Real.exp r)) :
    let T := cartesianTree xs
    let B := Real.exp (c1*u)
    (∑ p ∈ T.frontierPaths (B+Real.exp r),T.effectiveWeight B p) ≤ 2*W ∧
    ∀ L : ℝ,(∑ p ∈ T.bottomLayer B l r L,T.effectiveWeight B p) ≤ (2*Real.exp L)^Silver.nu*W := by
  let T := cartesianTree xs
  let B := Real.exp (c1*u)
  have hT := cartesianTree_valid xs
  have hsched : T.schedule=xs := cartesianTree_schedule xs
  have hup : 0<u := by linarith
  have hB0 : 0 ≤ B := Real.exp_nonneg _
  have hBL : B<Real.exp (u/4) := Real.exp_lt_exp.mpr (by nlinarith)
  have hBH : B<Real.exp ((1+2*ξ)*u) := Real.exp_lt_exp.mpr (by nlinarith)
  have hlow : Real.exp (u/4)-B ≤ Real.exp l := (Real.log_le_iff_le_exp (sub_pos.mpr hBL)).mp hl
  have hhigh : Real.exp r ≤ Real.exp ((1+2*ξ)*u)-B := (Real.le_log_iff_exp_le (sub_pos.mpr hBH)).mp hr
  have helr := Real.exp_le_exp.mpr hlr
  have hgap : 2*Real.exp (u/8) ≤ Real.exp (u/4) := by
    calc
      _ = Real.exp (Real.log 2+u/8) := by rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hrawR : Real.log (B+Real.exp r) ∈ Icc (u/8) ((1+3*ξ)*u) := by
    have hpos : 0<B+Real.exp r := by linarith [Real.exp_pos r]
    refine ⟨(Real.le_log_iff_exp_le hpos).mpr ?_,(Real.log_le_iff_le_exp hpos).mpr ?_⟩
    · have hrawlow : Real.exp (u/8) ≤ Real.exp (u/4) := Real.exp_le_exp.mpr (by linarith)
      linarith
    · have hrawhi : Real.exp ((1+2*ξ)*u) ≤ Real.exp ((1+3*ξ)*u) := Real.exp_le_exp.mpr (by nlinarith)
      linarith
  have hrawH : Real.log (B+Real.exp l/2) ∈ Icc (u/8) ((1+3*ξ)*u) := by
    have hpos : 0<B+Real.exp l/2 := by linarith [Real.exp_pos l]
    refine ⟨(Real.le_log_iff_exp_le hpos).mpr ?_,(Real.log_le_iff_le_exp hpos).mpr ?_⟩
    · linarith
    · have hrawhi : Real.exp ((1+2*ξ)*u) ≤ Real.exp ((1+3*ξ)*u) := Real.exp_le_exp.mpr (by nlinarith)
      linarith [Real.exp_pos l]
  have hexR : Real.exp (Real.log (B+Real.exp r))=B+Real.exp r := Real.exp_log (by linarith [Real.exp_pos r])
  have hexH : Real.exp (Real.log (B+Real.exp l/2))=B+Real.exp l/2 := Real.exp_log (by linarith [Real.exp_pos l])
  have hcutR := hbud.threshold _ hrawR (strictRankCount xs.length (fun j => xs[j.val]) (B+Real.exp r))
    (by rw [hexR]; exact strictRankCount_prefix _ _ _)
  have hcutH := hbud.threshold _ hrawH (strictRankCount xs.length (fun j => xs[j.val]) (B+Real.exp l/2))
    (by rw [hexH]; exact strictRankCount_prefix _ _ _)
  rw [hexR] at hcutR
  rw [hexH] at hcutH
  refine ⟨cartesian_frontier_budget xs B r W hB0 hK hcutR.1,?_⟩
  intro L
  apply T.threshold_layer_weight hT (T.bottomLayer B l r L) B l L W hB0
  · intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  · intro p hp
    obtain ⟨hpband,hplayer⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpv,hpB,hplog⟩ := Finset.mem_filter.mp hpband
    exact ⟨hpB,hplog.1,hplayer⟩
  · let Q := fun ys : List ℝ =>
      (strictRankCount ys.length (fun j => ys[j.val]) (B+Real.exp l/2) : ℝ)*(B+Real.exp l/2)^Silver.nu ≤ W
    change Q T.schedule
    rw [hsched]
    exact hcutH.1

end
end SilverAudit.Bands
