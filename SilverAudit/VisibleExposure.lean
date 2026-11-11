-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ActiveScoreCorrection

namespace SilverAudit.Tiles
open Bands MeasureTheory Set
noncomputable section
set_option maxHeartbeats 6500000

theorem list_exists_measurable {α : Type*} (Is : List α) (P : α → ℝ → Prop)
    (hP : ∀ a,MeasurableSet {y : ℝ | P a y}) :
    MeasurableSet {y : ℝ | ∃ a ∈ Is,P a y} := by
  induction Is with
  | nil => simpa using (MeasurableSet.empty : MeasurableSet (∅ : Set ℝ))
  | cons a Is ih =>
    simpa only [List.mem_cons,or_and_right,exists_or,exists_eq_left,Set.setOf_or] using (hP a).union ih

theorem weighted_constant_indicator_integrable (p : ℝ → Prop) [DecidablePred p]
    (hp : MeasurableSet {y : ℝ | p y}) (ν c l r : ℝ) :
    IntervalIntegrable (fun y => Real.exp (ν*y)*(if p y then c else 0)) volume l r := by
  have hf : IntervalIntegrable (fun y : ℝ => Real.exp (ν*y)*c) volume l r :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const).intervalIntegrable _ _
  have hi : IntervalIntegrable (({y : ℝ | p y}).indicator (fun y => Real.exp (ν*y)*c)) volume l r :=
    ⟨hf.1.indicator hp,hf.2.indicator hp⟩
  apply hi.congr
  intro y hy
  by_cases h : p y <;> simp [Set.indicator,h]

def stateVisibleStart (T : ScheduleTree) (Outer A : Finset (List Bool))
    (u B η L : ℝ) (s : CutState) (y : ℝ) (v : List Bool) : Prop :=
  ∃ p ∈ consecutivePairs s.1,p.1.gap=v ∧ stateVisiblePair T Outer A u B η L s y p.1 p.2

theorem stateVisibleStart_measurable (T : ScheduleTree) (Outer A : Finset (List Bool))
    (u B η L : ℝ) (s : CutState) (v : List Bool) :
    MeasurableSet {y : ℝ | stateVisibleStart T Outer A u B η L s y v} := by
  classical
  apply list_exists_measurable (consecutivePairs s.1)
  intro p
  by_cases heq : p.1.gap=v
  · simpa only [heq,true_and] using stateVisiblePair_measurable T Outer A u B η L s p.1 p.2
  · simpa only [heq,false_and,Set.setOf_false] using (MeasurableSet.empty : MeasurableSet (∅ : Set ℝ))

theorem stateVisibleStart_iff (T : ScheduleTree) (Outer A : Finset (List Bool))
    (u B Λ η L y : ℝ) (v : List Bool) :
    stateVisibleStart T Outer A u B η L (cutState T (B+Real.exp y)) y v ↔
      v ∈ activeStartVertices T (B+Real.exp y) (VisibleTilePair T Outer A u B Λ η L y) := by
  classical
  unfold stateVisibleStart activeStartVertices activeCutPairs
  simp only [Finset.mem_image,Finset.mem_filter,List.mem_toFinset]
  constructor
  · rintro ⟨p,hp,heq,hv⟩
    exact ⟨p,⟨hp,(stateVisiblePair_iff T Outer A u B Λ η L y p.1 p.2).mp hv⟩,heq⟩
  · rintro ⟨p,⟨hp,hv⟩,heq⟩
    exact ⟨p,hp,heq,(stateVisiblePair_iff T Outer A u B Λ η L y p.1 p.2).mpr hv⟩

theorem visible_start_indicator_integrable (T : ScheduleTree) (Outer A : Finset (List Bool))
    (u B Λ η L l r c : ℝ) (v : List Bool) :
    IntervalIntegrable (fun y => Real.exp (Silver.nu*y)*
      (if v ∈ activeStartVertices T (B+Real.exp y) (VisibleTilePair T Outer A u B Λ η L y) then c else 0)) volume l r := by
  classical
  let F : CutState → ℝ → ℝ := fun s y => Real.exp (Silver.nu*y)*
    (if stateVisibleStart T Outer A u B η L s y v then c else 0)
  have hF : ∀ s,IntervalIntegrable (F s) volume l r := fun s =>
    weighted_constant_indicator_integrable _ (stateVisibleStart_measurable T Outer A u B η L s v) Silver.nu c l r
  have hi := cut_state_interval_integrable T B l r F hF
  apply hi.congr
  intro y hy
  dsimp only [F]
  rw [stateVisibleStart_iff T Outer A u B Λ η L y v]
  split_ifs <;> rfl

def visibleExposureMass (T : ScheduleTree) (Outer A : Finset (List Bool))
    (u B Λ η L l r : ℝ) (v : List Bool) : ℝ :=
  ∫ y in l..r,Real.exp (Silver.nu*y)*
    (if v ∈ activeStartVertices T (B+Real.exp y) (VisibleTilePair T Outer A u B Λ η L y) then 1 else 0)

theorem active_starts_exposure_sum (T : ScheduleTree) (Outer A : Finset (List Bool))
    (u B Λ η L y : ℝ) (f : List Bool → ℝ) :
    (∑ v ∈ activeStartVertices T (B+Real.exp y) (VisibleTilePair T Outer A u B Λ η L y),f v)=
      ∑ v ∈ A,if v ∈ activeStartVertices T (B+Real.exp y) (VisibleTilePair T Outer A u B Λ η L y) then f v else 0 := by
  classical
  rw [← Finset.sum_filter]
  have heq : A.filter (fun v => v ∈ activeStartVertices T (B+Real.exp y) (VisibleTilePair T Outer A u B Λ η L y))=
      activeStartVertices T (B+Real.exp y) (VisibleTilePair T Outer A u B Λ η L y) := by
    ext v
    simp only [Finset.mem_filter]
    exact and_iff_right_of_imp (fun hv => visible_active_starts_subset T Outer A u B Λ η L y hv)
  rw [heq]

/-- Exact finite sum/integral interchange for the literal visible
successor exposure of each selected vertex. -/
theorem integral_active_starts (T : ScheduleTree) (Outer A : Finset (List Bool))
    (u B Λ η L l r : ℝ) (f : List Bool → ℝ) :
    (∫ y in l..r,Real.exp (Silver.nu*y)*
      ∑ v ∈ activeStartVertices T (B+Real.exp y) (VisibleTilePair T Outer A u B Λ η L y),f v)=
      ∑ v ∈ A,f v*visibleExposureMass T Outer A u B Λ η L l r v := by
  classical
  have heq : (fun y => Real.exp (Silver.nu*y)*
      ∑ v ∈ activeStartVertices T (B+Real.exp y) (VisibleTilePair T Outer A u B Λ η L y),f v)=
      (fun y => ∑ v ∈ A,Real.exp (Silver.nu*y)*
        (if v ∈ activeStartVertices T (B+Real.exp y) (VisibleTilePair T Outer A u B Λ η L y) then f v else 0)) := by
    funext y
    rw [active_starts_exposure_sum,Finset.mul_sum]
  rw [heq,intervalIntegral.integral_finsetSum (fun v hv => visible_start_indicator_integrable T Outer A u B Λ η L l r (f v) v)]
  apply Finset.sum_congr rfl
  intro v hv
  have hid : (fun y => Real.exp (Silver.nu*y)*
      (if v ∈ activeStartVertices T (B+Real.exp y) (VisibleTilePair T Outer A u B Λ η L y) then f v else 0))=
      (fun y => f v*(Real.exp (Silver.nu*y)*
        (if v ∈ activeStartVertices T (B+Real.exp y) (VisibleTilePair T Outer A u B Λ η L y) then 1 else 0))) := by
    funext y
    by_cases hm : v ∈ activeStartVertices T (B+Real.exp y) (VisibleTilePair T Outer A u B Λ η L y)
    · simp only [if_pos hm,mul_one]; ring
    · simp only [if_neg hm,mul_zero]
  rw [hid,intervalIntegral.integral_const_mul]
  rfl

theorem exposure_weighted_score_lower (T : ScheduleTree) (Outer A : Finset (List Bool))
    (u B Λ η L cstar l r c : ℝ)
    (hexposure : ∀ v ∈ A,c*T.effectiveWeight B v ≤ visibleExposureMass T Outer A u B Λ η L l r v) :
    c*(∑ v ∈ A,T.effectiveWeight B v*max (completeScore T v (tileDepth u) Λ cstar) 0) ≤
      ∫ y in l..r,Real.exp (Silver.nu*y)*
        ∑ v ∈ activeStartVertices T (B+Real.exp y) (VisibleTilePair T Outer A u B Λ η L y),
          max (completeScore T v (tileDepth u) Λ cstar) 0 := by
  rw [integral_active_starts,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v hv
  have hh := mul_le_mul_of_nonneg_right (hexposure v hv) (le_max_right (completeScore T v (tileDepth u) Λ cstar) 0)
  nlinarith only [hh]

end
end SilverAudit.Tiles
