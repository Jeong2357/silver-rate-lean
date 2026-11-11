-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CartesianBandBudgets

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 3000000

def ScheduleTree.badVertices (T : ScheduleTree) (S : Finset (List Bool)) (B Λ η : ℝ) : Finset (List Bool) := by
  classical
  exact S.filter (fun p => ¬ T.IsGood p B Λ η)

/-- Actual nongood vertices have total effective weight controlled by their
proved excess budget. The reciprocal squared tolerance is explicit. -/
theorem cartesian_bad_weight_budget : ∃ c > 0,∀ (T : ScheduleTree) (S : Finset (List Bool)) (B Λ η A : ℝ),
    2 ≤ B → 0 ≤ Λ → 0 < η → η ≤ 1 →
    (∀ p ∈ S,B < T.vertexValue p) → (∑ p ∈ S,T.splitExcess p B Λ) ≤ A →
    (∑ p ∈ T.badVertices S B Λ η,T.effectiveWeight B p) ≤ A/(c*η^2) := by
  obtain ⟨c,hc,hbound⟩ := cartesian_bad_excess
  refine ⟨c,hc,fun T S B Λ η A hB hΛ hη hη1 hsteps hbudget => ?_⟩
  classical
  let bad := S.filter (fun p => ¬ T.IsGood p B Λ η)
  have hpartial : (∑ p ∈ bad,T.splitExcess p B Λ) ≤ A := by
    calc
      _ ≤ ∑ p ∈ S,T.splitExcess p B Λ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun p hp hnot => T.splitExcess_nonneg p B Λ hB hΛ (hsteps p hp))
      _ ≤ A := hbudget
  have hsum : (c*η^2)*(∑ p ∈ bad,T.effectiveWeight B p) ≤ ∑ p ∈ bad,T.splitExcess p B Λ := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hpS,hbad⟩ := Finset.mem_filter.mp hp
    exact hbound T p B Λ η hB hΛ hη.le hη1 (hsteps p hpS) hbad
  have hcoeff : 0 < c*η^2 := mul_pos hc (sq_pos_of_pos hη)
  apply (le_div_iff₀ hcoeff).mpr
  change (∑ p ∈ bad,T.effectiveWeight B p)*(c*η^2) ≤ A
  nlinarith

/-- The same actual excess budget controls the absolute gains of all
nongood vertices, with an explicit tolerance-dependent constant. -/
theorem cartesian_bad_absolute_gain_budget : ∃ c > 0,∃ G > 0,
    ∀ (T : ScheduleTree) (S : Finset (List Bool)) (B Λ η A : ℝ),
    2 ≤ B → 0 ≤ Λ → 0 < η → η ≤ 1 →
    (∀ p ∈ S,B < T.vertexValue p) → (∑ p ∈ S,T.splitExcess p B Λ) ≤ A →
    (∑ p ∈ T.badVertices S B Λ η,T.effectiveWeight B p*|T.splitGain p B Λ|) ≤
      G*(A/(c*η^2)+A) := by
  obtain ⟨c,hc,hbad⟩ := cartesian_bad_weight_budget
  obtain ⟨G,hG,hgain⟩ := cartesian_gain_abs_control
  refine ⟨c,hc,G,hG,fun T S B Λ η A hB hΛ hη hη1 hsteps hbudget => ?_⟩
  classical
  let bad := S.filter (fun p => ¬ T.IsGood p B Λ η)
  have hw := hbad T S B Λ η A hB hΛ hη hη1 hsteps hbudget
  have hE : (∑ p ∈ bad,T.splitExcess p B Λ) ≤ A := by
    calc
      _ ≤ ∑ p ∈ S,T.splitExcess p B Λ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun p hp hnot => T.splitExcess_nonneg p B Λ hB hΛ (hsteps p hp))
      _ ≤ A := hbudget
  have hh := Finset.sum_le_sum (s := bad) (fun p hp => hgain T p B Λ hB hΛ (hsteps p (Finset.mem_filter.mp hp).1))
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add hw hE) hG.le)

end
end SilverAudit.Bands
