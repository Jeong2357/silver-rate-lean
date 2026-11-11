-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.StructuralWeightLemma

namespace SilverAudit.Bands
open Silver SignedIntervals
noncomputable section
set_option maxHeartbeats 3800000

def ScheduleTree.leftDebt (T : ScheduleTree) (p : List Bool) : ℝ :=
  drawdown (T.descend (p++[false])).schedule

theorem ScheduleTree.leftDebt_nonneg (T : ScheduleTree) (p : List Bool) : 0 ≤ T.leftDebt p := drawdown_nonneg _

/-- On an actual good signed split, the capped deficit is the full
chronological left-interval drawdown. -/
theorem ScheduleTree.good_debt_eq (T : ScheduleTree) (p : List Bool) (B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η ≤ 1/2) (hg : T.IsGood p B Λ η) :
    T.paddedMass (p++[false]) B Λ+T.paddedMass (p++[true]) B Λ+(T.vertexValue p-B)-T.paddedMass p B Λ=
      T.leftDebt p := by
  obtain ⟨ha,hb,ht,haz,hz,hdef⟩ := T.actual_split_masses p B Λ hB hΛ hg.1
  apply good_deficit_is_debt (T.leftDebt p)
    (T.vertexValue p+prefixMax (T.descend (p++[true])).schedule) (T.vertexValue p-B) _ η ht
    (by linarith [prefixMax_nonneg (T.descend (p++[true])).schedule]) (by linarith) hdef hg.2.2

theorem ScheduleTree.good_debt_small (T : ScheduleTree) (p : List Bool) (B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η ≤ 1/2) (hg : T.IsGood p B Λ η) :
    T.leftDebt p ≤ η*(T.vertexValue p-B) := by
  rw [← T.good_debt_eq p B Λ η hB hΛ hη hg]
  exact hg.2.2

/-- The literal debt-to-pivot ratio of each good vertex is paid by its
actual excess with a universal positive constant. -/
theorem good_debt_cost : ∃ c : ℝ,0<c ∧ ∀ (T : ScheduleTree) (p : List Bool) (B Λ η : ℝ),
    2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ 1/2 → T.IsGood p B Λ η →
      c*T.effectiveWeight B p*(T.leftDebt p/(T.vertexValue p-B)) ≤ T.splitExcess p B Λ := by
  obtain ⟨c,hc,C,hC,hbound⟩ := Silver.max_plus_excess
  refine ⟨c,hc,fun T p B Λ η hB hΛ hη hη1 hg => ?_⟩
  obtain ⟨ha,hb,ht,haz,hz,hdef⟩ := T.actual_split_masses p B Λ hB hΛ hg.1
  have heq := T.good_debt_eq p B Λ η hB hΛ hη1 hg
  have hsmall := T.good_debt_small p B Λ η hB hΛ hη1 hg
  have hratio : T.leftDebt p/(T.vertexValue p-B) ≤ 1 := by
    apply (div_le_iff₀ ht).mpr
    nlinarith only [hsmall,hη1,ht]
  have hle : T.leftDebt p/(T.vertexValue p-B) ≤
      min 1 ((Real.log (T.paddedMass (p++[false]) B Λ/(rho*(T.vertexValue p-B))))^2+
        (Real.log (T.paddedMass (p++[true]) B Λ/(rho*(T.vertexValue p-B))))^2+
        (T.paddedMass (p++[false]) B Λ+T.paddedMass (p++[true]) B Λ+(T.vertexValue p-B)-T.paddedMass p B Λ)/(T.vertexValue p-B)) := by
    apply le_min hratio
    rw [heq]
    linarith [sq_nonneg (Real.log (T.paddedMass (p++[false]) B Λ/(rho*(T.vertexValue p-B)))),
      sq_nonneg (Real.log (T.paddedMass (p++[true]) B Λ/(rho*(T.vertexValue p-B))))]
  have hscalar := (hbound (T.paddedMass (p++[false]) B Λ) (T.paddedMass (p++[true]) B Λ)
    (T.vertexValue p-B) (T.paddedMass p B Λ) ha hb ht haz hz).1
  have hh := (mul_le_mul_of_nonneg_left hle (mul_nonneg hc.le (Real.rpow_nonneg ht.le nu))).trans hscalar
  simpa only [ScheduleTree.effectiveWeight,max_eq_left (sub_nonneg.mpr hg.1.le),ScheduleTree.splitExcess] using hh

end
end SilverAudit.Bands
