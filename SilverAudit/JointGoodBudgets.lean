-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.DelayedLogCondition

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 3400000

def ScheduleTree.IsJointGood (T : ScheduleTree) (p : List Bool) (B Λ η : ℝ) : Prop :=
  T.IsGood p B Λ η ∧ T.positivePart.IsGood p B Λ η

def ScheduleTree.jointBadVertices (T : ScheduleTree) (S : Finset (List Bool)) (B Λ η : ℝ) : Finset (List Bool) := by
  classical
  exact S.filter (fun p => ¬T.IsJointGood p B Λ η)

/-- Failure of either the signed or positive-mass good condition incurs
the same quantitative weight cost in the sum of the two literal excesses. -/
theorem cartesian_joint_bad_excess : ∃ c : ℝ,0<c ∧
    ∀ (T : ScheduleTree) (p : List Bool) (B Λ η : ℝ),T.Cartesian →
      2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ 1 → B<T.vertexValue p → ¬T.IsJointGood p B Λ η →
      c*η^2*T.effectiveWeight B p ≤ T.splitExcess p B Λ+T.positivePart.splitExcess p B Λ := by
  obtain ⟨c,hc,hcost⟩ := cartesian_bad_excess
  refine ⟨c,hc,fun T p B Λ η hT hB hΛ hη hη1 hstep hbad => ?_⟩
  have hstepP : B<T.positivePart.vertexValue p := by rw [T.positivePart_value_eq hT p]; exact hstep
  have hE := T.splitExcess_nonneg p B Λ hB hΛ hstep
  have hEP := T.positivePart.splitExcess_nonneg p B Λ hB hΛ hstepP
  by_cases hg : T.IsGood p B Λ η
  · have hbadP : ¬T.positivePart.IsGood p B Λ η := fun hh => hbad ⟨hg,hh⟩
    have hh := hcost T.positivePart p B Λ η hB hΛ hη hη1 hstepP hbadP
    rw [T.positivePart_weight hT B p] at hh
    linarith only [hh,hE]
  · have hh := hcost T p B Λ η hB hΛ hη hη1 hstep hg
    linarith only [hh,hEP]

theorem cartesian_joint_bad_weight : ∃ c : ℝ,0<c ∧
    ∀ (T : ScheduleTree) (S : Finset (List Bool)) (B Λ η A : ℝ),T.Cartesian →
      2 ≤ B → 0 ≤ Λ → 0<η → η ≤ 1 → (∀ p ∈ S,B<T.vertexValue p) →
      (∑ p ∈ S,(T.splitExcess p B Λ+T.positivePart.splitExcess p B Λ)) ≤ A →
      (∑ p ∈ T.jointBadVertices S B Λ η,T.effectiveWeight B p) ≤ A/(c*η^2) := by
  obtain ⟨c,hc,hcost⟩ := cartesian_joint_bad_excess
  refine ⟨c,hc,fun T S B Λ η A hT hB hΛ hη hη1 hsteps hbudget => ?_⟩
  classical
  let bad := T.jointBadVertices S B Λ η
  have hpartial : (∑ p ∈ bad,(T.splitExcess p B Λ+T.positivePart.splitExcess p B Λ)) ≤ A := by
    calc
      _ ≤ ∑ p ∈ S,(T.splitExcess p B Λ+T.positivePart.splitExcess p B Λ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p hp hnot =>
          add_nonneg (T.splitExcess_nonneg p B Λ hB hΛ (hsteps p hp))
            (T.positivePart.splitExcess_nonneg p B Λ hB hΛ (by rw [T.positivePart_value_eq hT p]; exact hsteps p hp)))
      _ ≤ A := hbudget
  have hsum : (c*η^2)*(∑ p ∈ bad,T.effectiveWeight B p) ≤
      ∑ p ∈ bad,(T.splitExcess p B Λ+T.positivePart.splitExcess p B Λ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hpS,hbad⟩ := Finset.mem_filter.mp hp
    exact hcost T p B Λ η hT hB hΛ hη.le hη1 (hsteps p hpS) hbad
  apply (le_div_iff₀ (mul_pos hc (sq_pos_of_pos hη))).mpr
  nlinarith only [hsum,hpartial]

end
end SilverAudit.Bands
