-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.SuccessorShadowBudget

namespace SilverAudit.Tiles
open Bands SignedIntervals MeasureTheory Set
noncomputable section
set_option maxHeartbeats 6500000

theorem shadowMass_nonneg (ν a b : ℝ) (hν : 0<ν) (hab : a ≤ b) : 0 ≤ shadowMass ν a b :=
  div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab hν.le))) hν.le

theorem weighted_active_starts_integrable (T : ScheduleTree) (Outer A : Finset (List Bool))
    (u B Λ η L l r : ℝ) (f : List Bool → ℝ) :
    IntervalIntegrable (fun y => Real.exp (Silver.nu*y)*
      ∑ v ∈ activeStartVertices T (B+Real.exp y) (VisibleTilePair T Outer A u B Λ η L y),f v) volume l r := by
  have hi : ∀ v ∈ A,IntervalIntegrable (fun y => Real.exp (Silver.nu*y)*
      (if v ∈ activeStartVertices T (B+Real.exp y) (VisibleTilePair T Outer A u B Λ η L y) then f v else 0)) volume l r :=
    fun v hv => visible_start_indicator_integrable T Outer A u B Λ η L l r (f v) v
  apply (IntervalIntegrable.sum A hi).congr
  intro y hy
  simp only [Finset.sum_apply]
  rw [active_starts_exposure_sum T Outer A u B Λ η L y f,Finset.mul_sum]

theorem active_start_integral_upper (T : ScheduleTree) (Outer A : Finset (List Bool))
    (u B Λ η L l r : ℝ) (f : List Bool → ℝ) (hlr : l ≤ r)
    (helig : ∀ v ∈ A,B<T.vertexValue v) (hf : ∀ v ∈ A,0 ≤ f v) :
    (∫ y in l..r,Real.exp (Silver.nu*y)*
      ∑ v ∈ activeStartVertices T (B+Real.exp y) (VisibleTilePair T Outer A u B Λ η L y),f v) ≤
      shadowMass Silver.nu (Real.log Silver.rho/4) (Real.log Silver.rho/2)*
        (∑ v ∈ A,T.effectiveWeight B v*f v) := by
  rw [integral_active_starts,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v hv
  have hh := mul_le_mul_of_nonneg_left
    (visibleExposureMass_upper T Outer A u B Λ η L l r v hlr (helig v hv)) (hf v hv)
  nlinarith only [hh]

theorem active_pair_card_sum (T : ScheduleTree) (θ : ℝ) (keep : CutBlock → CutBlock → Prop) :
    ((activeCutPairs T θ keep).card : ℝ)=∑ v ∈ activeStartVertices T θ keep,(1:ℝ) := by
  classical
  rw [Finset.sum_const,nsmul_eq_mul,mul_one]
  have hh := Finset.card_image_of_injOn (active_first_injective T θ keep)
  exact_mod_cast hh.symm

theorem cartesian_vertex_nonneg (T : ScheduleTree) (hT : T.Cartesian) (p : List Bool) :
    0 ≤ T.vertexValue p := by
  induction T generalizing p with
  | leaf xs => exact le_rfl
  | node left q right ihL ihR =>
    cases p with
    | nil => exact hT.2.2.1.le
    | cons b p =>
      cases b
      · exact ihL hT.1 p
      · exact ihR hT.2.1 p

/-- Integrating the exact positive-score correction: exterior debt and
unit overhead stay on their original vertices, while the fallback's
successor terms are bounded by a fixed visible-window shadow sum. -/
theorem active_positive_score_integral_bound (T : ScheduleTree) (Outer A : Finset (List Bool))
    (u B Λ η L C cstar l r : ℝ) (hB : 2 ≤ B) (hu : 0<u) (hC : 0 ≤ C) (hlr : l ≤ r) :
    (∫ y in l..r,Real.exp (Silver.nu*y)*
      ∑ v ∈ activeStartVertices T (B+Real.exp y) (VisibleTilePair T Outer A u B Λ η L y),
        max (completeScore T v (tileDepth u) Λ cstar) 0) ≤
      (∫ y in l..r,Real.exp (Silver.nu*y)*adjacentPositiveScore
        (VisibleTilePair T Outer A u B Λ η L y) (pairScore T u Λ C cstar) (cutBlocks T (B+Real.exp y)))+
      8*(∫ y in l..r,Real.exp (Silver.nu*y)*
        ∑ v ∈ activeStartVertices T (B+Real.exp y) (VisibleTilePair T Outer A u B Λ η L y),
          drawdown (T.descend v).schedule/T.vertexValue (followingExterior v))+
      (C/u)*(∫ y in l..r,Real.exp (Silver.nu*y)*
        ∑ v ∈ activeStartVertices T (B+Real.exp y) (VisibleTilePair T Outer A u B Λ η L y),(1:ℝ))+
      C*(∫ y in l..r,Real.exp (Silver.nu*y)*∑ v ∈ shallowCandidates Outer,successorShadow T B Λ L y v) := by
  have hS := weighted_active_starts_integrable T Outer A u B Λ η L l r
    (fun v => max (completeScore T v (tileDepth u) Λ cstar) 0)
  have hG := visible_pair_score_integrable T Outer A u B Λ η L C cstar l r
  have hD := weighted_active_starts_integrable T Outer A u B Λ η L l r
    (fun v => drawdown (T.descend v).schedule/T.vertexValue (followingExterior v))
  have hN := weighted_active_starts_integrable T Outer A u B Λ η L l r (fun _ => 1)
  have hF := successor_shadow_integrable T (shallowCandidates Outer) B Λ L l r
  have hsum := ((hG.add (hD.const_mul 8)).add (hN.const_mul (C/u))).add (hF.const_mul C)
  have hb := intervalIntegral.integral_mono_on hlr hS hsum (fun y hy => by
    have hp := active_positive_score_bound T (B+Real.exp y) u Λ C cstar (by linarith [Real.exp_pos y]) hu hC
      (VisibleTilePair T Outer A u B Λ η L y)
    rw [active_pair_card_sum] at hp
    have hw := mul_le_mul_of_nonneg_left hp (Real.exp_pos (Silver.nu*y)).le
    have hf := mul_le_mul_of_nonneg_left (visible_successor_shadow_bound T Outer A u B Λ η L y)
      (mul_nonneg (Real.exp_pos (Silver.nu*y)).le hC)
    nlinarith only [hw,hf])
  rw [intervalIntegral.integral_add ((hG.add (hD.const_mul 8)).add (hN.const_mul (C/u))) (hF.const_mul C),
    intervalIntegral.integral_add (hG.add (hD.const_mul 8)) (hN.const_mul (C/u)),
    intervalIntegral.integral_add hG (hD.const_mul 8)] at hb
  simp only [intervalIntegral.integral_const_mul] at hb
  exact hb

end
end SilverAudit.Tiles
