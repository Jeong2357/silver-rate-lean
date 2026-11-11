-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.FrontierGapLifetime

namespace SilverAudit.Tiles
open Bands MeasureTheory Set
noncomputable section
set_option maxHeartbeats 6800000

theorem cut_state_const_predicate_measurable (T : ScheduleTree) (B : ℝ) (P : CutState → Prop) :
    MeasurableSet {y : ℝ | P (cutState T (B+Real.exp y))} := by
  classical
  apply cut_state_measurable_set T B (fun s _ => P s)
  intro s
  by_cases hs : P s
  · simpa only [hs,Set.setOf_true] using (MeasurableSet.univ : MeasurableSet (Set.univ : Set ℝ))
  · simpa only [hs,Set.setOf_false] using (MeasurableSet.empty : MeasurableSet (∅ : Set ℝ))

def frontierGapSet (T : ScheduleTree) (B : ℝ) (v : List Bool) : Set ℝ :=
  {y : ℝ | v ∈ T.frontierPaths (B+Real.exp y)}

theorem frontierGapSet_measurable (T : ScheduleTree) (B : ℝ) (v : List Bool) :
    MeasurableSet (frontierGapSet T B v) := by
  have hh := cut_state_const_predicate_measurable T B
    (fun s => v ∈ s.1.map CutBlock.gap++[s.2])
  have heq : {y : ℝ | v ∈ (cutState T (B+Real.exp y)).1.map CutBlock.gap++[(cutState T (B+Real.exp y)).2]}=
      frontierGapSet T B v := by
    ext y
    change v ∈ (cutBlocks T (B+Real.exp y)).map CutBlock.gap++[rightmostFrontier T (B+Real.exp y)] ↔
      v ∈ T.frontierPaths (B+Real.exp y)
    rw [cutBlocks_gap_list,← frontierList_toFinset,List.mem_toFinset]
  rwa [heq] at hh

/-- A finite-band version of the source half-line exponential bound. It
needs only measurable support below the interval's creating threshold. -/
theorem exponential_set_integral_upper (ν z l r : ℝ) (E : Set ℝ) (hν : 0<ν) (hlr : l ≤ r)
    (hE : MeasurableSet E) (hsupport : E ⊆ Iic z) :
    (∫ y in l..r,E.indicator (fun y => Real.exp (ν*y)) y) ≤ Real.exp (ν*z)/ν := by
  rw [intervalIntegral.integral_of_le hlr,integral_indicator hE,Measure.restrict_restrict hE]
  by_cases hlz : l ≤ z
  · have he : Continuous (fun y : ℝ => Real.exp (ν*y)) := by fun_prop
    have hsub : E ∩ Ioc l r ⊆ Icc l z := fun y hy => ⟨hy.2.1.le,hsupport hy.1⟩
    have hm := setIntegral_mono_set (he.continuousOn.integrableOn_Icc :
      IntegrableOn (fun y : ℝ => Real.exp (ν*y)) (Icc l z) volume)
      (Filter.Eventually.of_forall (fun y => (Real.exp_pos (ν*y)).le)) hsub.eventuallyLE
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hlz,integral_exp_linear _ _ _ hν.ne'] at hm
    exact hm.trans (div_le_div_of_nonneg_right (by linarith [Real.exp_pos (ν*l)]) hν.le)
  · have heq : E ∩ Ioc l r=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hh := hsupport hy.1
      change y ≤ z at hh
      linarith only [hh,hy.2.1,lt_of_not_ge hlz]
    rw [heq,setIntegral_empty]
    exact (div_pos (Real.exp_pos _) hν).le

theorem frontier_gap_indicator_integrable (T : ScheduleTree) (B l r : ℝ) (v : List Bool) :
    IntervalIntegrable (fun y => Real.exp (Silver.nu*y)*
      (if v ∈ T.frontierPaths (B+Real.exp y) then (1:ℝ) else 0)) volume l r :=
  weighted_constant_indicator_integrable _ (frontierGapSet_measurable T B v) _ _ _ _

/-- Source tiles-gap-integral: each literal child interval has exponential
lifetime at most nu^{-1} times its actual creating parent weight. -/
theorem created_gap_exposure (T : ScheduleTree) (B l r : ℝ) (p : List Bool) (b : Bool)
    (hlr : l ≤ r) (hp : B<T.vertexValue p) :
    (∫ y in l..r,Real.exp (Silver.nu*y)*
      (if p++[b] ∈ T.frontierPaths (B+Real.exp y) then (1:ℝ) else 0)) ≤ T.effectiveWeight B p/Silver.nu := by
  classical
  have hsupport : frontierGapSet T B (p++[b]) ⊆ Iic (Real.log (T.vertexValue p-B)) := by
    intro y hy
    have hh := (frontier_gap_before_parent T B y (p++[b]) hy (by simp)).2
    simpa using hh.le
  have hb := exponential_set_integral_upper Silver.nu (Real.log (T.vertexValue p-B)) l r
    (frontierGapSet T B (p++[b])) Silver.nu_positive hlr (frontierGapSet_measurable T B _) hsupport
  rw [T.exp_effectiveWeight B p hp] at hb
  have heq : (fun y => Real.exp (Silver.nu*y)*
      (if p++[b] ∈ T.frontierPaths (B+Real.exp y) then (1:ℝ) else 0))=
      (frontierGapSet T B (p++[b])).indicator (fun y => Real.exp (Silver.nu*y)) := by
    funext y
    by_cases hy : p++[b] ∈ T.frontierPaths (B+Real.exp y)
    · simp only [if_pos hy,mul_one,Set.indicator,frontierGapSet,Set.mem_setOf_eq,if_pos hy]
    · simp only [if_neg hy,mul_zero,Set.indicator,frontierGapSet,Set.mem_setOf_eq,if_neg hy]
  rw [heq]
  exact hb

theorem created_gap_family_budget (T : ScheduleTree) (P : Finset (List Bool)) (B l r : ℝ)
    (hlr : l ≤ r) (helig : ∀ p ∈ P,B<T.vertexValue p) :
    (∑ p ∈ P,∑ b : Bool,∫ y in l..r,Real.exp (Silver.nu*y)*
      (if p++[b] ∈ T.frontierPaths (B+Real.exp y) then (1:ℝ) else 0)) ≤
      (2/Silver.nu)*(∑ p ∈ P,T.effectiveWeight B p) := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  rw [Fintype.sum_bool]
  have hL := created_gap_exposure T B l r p false hlr (helig p hp)
  have hR := created_gap_exposure T B l r p true hlr (helig p hp)
  have hid : (2/Silver.nu)*T.effectiveWeight B p=2*(T.effectiveWeight B p/Silver.nu) := by ring
  rw [hid]
  linarith only [hL,hR]

end
end SilverAudit.Tiles
