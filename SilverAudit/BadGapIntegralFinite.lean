-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.BadGapIntegrability

namespace SilverAudit.Tiles
open Bands MeasureTheory Set
noncomputable section
set_option maxHeartbeats 7500000

theorem initial_exp_integral_upper (ν l r : ℝ) (hν : 0<ν) :
    (∫ y in l..r,Real.exp (ν*y)) ≤ Real.exp (ν*r)/ν := by
  rw [integral_exp_linear ν l r hν.ne']
  exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (ν*l)]) hν.le

theorem created_family_count_integrable (T : ScheduleTree) (P : Finset (List Bool)) (B l r : ℝ) :
    IntervalIntegrable (fun y => Real.exp (Silver.nu*y)*
      ∑ p ∈ P,∑ b : Bool,if p++[b] ∈ T.frontierPaths (B+Real.exp y) then (1:ℝ) else 0) volume l r := by
  classical
  have hi (p : List Bool) : IntervalIntegrable (fun y => Real.exp (Silver.nu*y)*
      ∑ b : Bool,if p++[b] ∈ T.frontierPaths (B+Real.exp y) then (1:ℝ) else 0) volume l r := by
    apply (IntervalIntegrable.sum Finset.univ (fun b hb => frontier_gap_indicator_integrable T B l r (p++[b]))).congr
    intro y hy
    simp only [Finset.sum_apply,Finset.mul_sum]
  apply (IntervalIntegrable.sum P (fun p hp => hi p)).congr
  intro y hy
  simp only [Finset.sum_apply,Finset.mul_sum]

theorem created_family_count_integral (T : ScheduleTree) (P : Finset (List Bool)) (B l r : ℝ) :
    (∫ y in l..r,Real.exp (Silver.nu*y)*
      ∑ p ∈ P,∑ b : Bool,if p++[b] ∈ T.frontierPaths (B+Real.exp y) then (1:ℝ) else 0)=
      ∑ p ∈ P,∑ b : Bool,∫ y in l..r,Real.exp (Silver.nu*y)*
        (if p++[b] ∈ T.frontierPaths (B+Real.exp y) then (1:ℝ) else 0) := by
  classical
  have hi (p : List Bool) : IntervalIntegrable (fun y => ∑ b : Bool,Real.exp (Silver.nu*y)*
      (if p++[b] ∈ T.frontierPaths (B+Real.exp y) then (1:ℝ) else 0)) volume l r := by
    apply (IntervalIntegrable.sum Finset.univ (fun b hb => frontier_gap_indicator_integrable T B l r (p++[b]))).congr
    intro y hy
    simp only [Finset.sum_apply]
  have heq : (fun y => Real.exp (Silver.nu*y)*
      ∑ p ∈ P,∑ b : Bool,if p++[b] ∈ T.frontierPaths (B+Real.exp y) then (1:ℝ) else 0)=
      (fun y => ∑ p ∈ P,∑ b : Bool,Real.exp (Silver.nu*y)*
        (if p++[b] ∈ T.frontierPaths (B+Real.exp y) then (1:ℝ) else 0)) := by
    funext y
    simp only [Finset.mul_sum]
  rw [heq,intervalIntegral.integral_finsetSum (fun p hp => hi p)]
  apply Finset.sum_congr rfl
  intro p hp
  rw [intervalIntegral.integral_finsetSum (fun b hb => frontier_gap_indicator_integrable T B l r (p++[b]))]

theorem exception_window_count_integrable (T : ScheduleTree) (R : Finset (List Bool)) (B ell l r : ℝ) :
    IntervalIntegrable (fun y => Real.exp (Silver.nu*y)*∑ v ∈ R,
      (Icc (Real.log (T.vertexValue v-B)) (Real.log (T.vertexValue v-B)+ell)).indicator (fun _ => (1:ℝ)) y) volume l r := by
  classical
  apply (IntervalIntegrable.sum R (fun v hv => weighted_window_integrable Silver.nu
    (Real.log (T.vertexValue v-B)) (Real.log (T.vertexValue v-B)+ell) 1 l r)).congr
  intro y hy
  simp only [Finset.sum_apply,Finset.mul_sum]

theorem exception_window_count_integral_upper (T : ScheduleTree) (R : Finset (List Bool)) (B ell l r : ℝ)
    (hell : 0 ≤ ell) (hlr : l ≤ r) (helig : ∀ v ∈ R,B<T.vertexValue v) :
    (∫ y in l..r,Real.exp (Silver.nu*y)*∑ v ∈ R,
      (Icc (Real.log (T.vertexValue v-B)) (Real.log (T.vertexValue v-B)+ell)).indicator (fun _ => (1:ℝ)) y) ≤
      shadowMass Silver.nu 0 ell*(∑ v ∈ R,T.effectiveWeight B v) := by
  classical
  have heq : (fun y => Real.exp (Silver.nu*y)*∑ v ∈ R,
      (Icc (Real.log (T.vertexValue v-B)) (Real.log (T.vertexValue v-B)+ell)).indicator (fun _ => (1:ℝ)) y)=
      (fun y => ∑ v ∈ R,Real.exp (Silver.nu*y)*
        (Icc (Real.log (T.vertexValue v-B)) (Real.log (T.vertexValue v-B)+ell)).indicator (fun _ => (1:ℝ)) y) := by
    funext y
    rw [Finset.mul_sum]
  rw [heq,intervalIntegral.integral_finsetSum (fun v hv => weighted_window_integrable Silver.nu
    (Real.log (T.vertexValue v-B)) (Real.log (T.vertexValue v-B)+ell) 1 l r),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v hv
  have hh := weighted_window_integral_le Silver.nu (Real.log (T.vertexValue v-B))
    (Real.log (T.vertexValue v-B)+ell) 1 l r (by norm_num) (by linarith) hlr
  have hm := integral_shadow_mass Silver.nu (Real.log (T.vertexValue v-B)) 0 ell Silver.nu_positive.ne'
  simp only [add_zero] at hm
  rw [hm,T.exp_effectiveWeight B v (helig v hv),one_mul] at hh
  exact hh

/-- The exact finite source successor-gap integral bound, including all
ways a gap can fail the shallow-successor conditions. -/
theorem bad_gap_integral_finite (T : ScheduleTree) (hT : T.Cartesian) (B Λ η l r ell : ℝ)
    (hB : 0 ≤ B) (hlr : l ≤ r) (hell : 0 ≤ ell) :
    (∫ y in l..r,Real.exp (Silver.nu*y)*
      (badSuccessorGaps T (T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η) B η ell y).card) ≤
      (Real.exp (Silver.nu*r)/Silver.nu)*(T.frontierPaths (B+Real.exp r)).card+
        (2/Silver.nu)*(∑ p ∈ birthExceptions T B Λ η l r ell,T.effectiveWeight B p)+
        shadowMass Silver.nu 0 ell*(∑ p ∈ successorExceptions T B Λ η l r ell,T.effectiveWeight B p) := by
  have hi := bad_gap_count_integrable T (T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η) B η ell l r
  have h0 : IntervalIntegrable (fun y => Real.exp (Silver.nu*y)*(T.frontierPaths (B+Real.exp r)).card) volume l r := by
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const).intervalIntegrable _ _
  have h1 := created_family_count_integrable T (birthExceptions T B Λ η l r ell) B l r
  have h2 := exception_window_count_integrable T (successorExceptions T B Λ η l r ell) B ell l r
  have hb := intervalIntegral.integral_mono_on hlr hi ((h0.add h1).add h2) (fun y hy => by
    have hm := mul_le_mul_of_nonneg_left (bad_gap_count_majorant T hT B Λ η l r ell y hB hy) (Real.exp_pos (Silver.nu*y)).le
    nlinarith only [hm])
  rw [intervalIntegral.integral_add (h0.add h1) h2,intervalIntegral.integral_add h0 h1,
    intervalIntegral.integral_mul_const,created_family_count_integral] at hb
  have hb0 := mul_le_mul_of_nonneg_right (initial_exp_integral_upper Silver.nu l r Silver.nu_positive)
    (Nat.cast_nonneg (T.frontierPaths (B+Real.exp r)).card : (0:ℝ) ≤ (T.frontierPaths (B+Real.exp r)).card)
  have hb1 := created_gap_family_budget T (birthExceptions T B Λ η l r ell) B l r hlr
    (fun p hp => (Finset.mem_filter.mp (birthExceptions_subset T B Λ η l r ell hp)).2.1)
  have hb2 := exception_window_count_integral_upper T (successorExceptions T B Λ η l r ell) B ell l r hell hlr
    (fun p hp => (Finset.mem_filter.mp (successorExceptions_subset T B Λ η l r ell hp)).2.1)
  linarith only [hb,hb0,hb1,hb2]

end
end SilverAudit.Tiles
