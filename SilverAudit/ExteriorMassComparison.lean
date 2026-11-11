-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ExteriorCutoff

namespace SilverAudit.Bands
open Silver SignedIntervals
noncomputable section
set_option maxHeartbeats 3200000

theorem good_interval_height (T : ScheduleTree) (p : List Bool) (B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : 0 ≤ η) (hηq : η ≤ 1/4)
    (hg : T.IsGood p B Λ η) (hterm : terminalPathPadding p Λ=0)
    (hpad : B ≤ (T.vertexValue p-B)/4) :
    T.vertexValue p ≤ 2*T.intervalMass p := by
  have ha := T.good_child_mass_lower p false B Λ η hB hΛ hη hηq hg
  have haz := (T.actual_split_masses p B Λ hB hΛ hg.1).2.2.2.1
  have hm := ha.trans haz
  unfold ScheduleTree.paddedMass at hm
  rw [hterm,add_zero] at hm
  unfold ScheduleTree.intervalMass
  linarith only [hm,hpad,hB]

theorem good_positive_mass_upper : ∃ δ : ℝ,0<δ ∧ ∀ (T : ScheduleTree) (p : List Bool) (B Λ η : ℝ),
    T.Cartesian → 2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ →
    T.IsJointGood p B Λ η → terminalPathPadding p Λ=0 →
    positiveMass (T.descend p).schedule ≤ (rho^2+1)*T.vertexValue p := by
  obtain ⟨δ,hδ,hbound⟩ := good_parent_mass_upper
  refine ⟨δ,hδ,fun T p B Λ η hT hB hΛ hη hηδ hg hterm => ?_⟩
  have hh := hbound η hη hηδ (T.positivePart.goodPivot p B Λ η hB hΛ hg.2)
  change T.positivePart.paddedMass p B Λ ≤ (rho^2+1)*(T.positivePart.vertexValue p-B) at hh
  rw [T.positivePart_mass p B Λ,hterm,add_zero,T.positivePart_value_eq hT p] at hh
  have hB0 : 0 ≤ B := by linarith
  nlinarith only [hh,hB0,mul_nonneg (by positivity : (0:ℝ) ≤ rho^2+1) hB0]

theorem exterior_negative_mass_small : ∃ δ : ℝ,0<δ ∧ δ ≤ 1/4 ∧
    ∀ (T : ScheduleTree) (p : List Bool) (j : ℕ) (B Λ η H : ℝ),
    T.Cartesian → 2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → 0 ≤ H →
    T.IsJointGood p B Λ η → terminalPathPadding p Λ=0 → ¬T.Cancels p η →
    T.vertexValue p ≤ H*T.intervalMass (exteriorLine p (j+1)) →
    negativeMass (T.descend (exteriorLine p (j+1))).schedule ≤
      (rho^2+2)*η*H*T.intervalMass (exteriorLine p (j+1)) := by
  obtain ⟨δ0,hδ0,hmass⟩ := good_positive_mass_upper
  let δ := min δ0 (1/4)
  refine ⟨δ,lt_min hδ0 (by norm_num),min_le_right _ _,fun T p j B Λ η H hT hB hΛ hη hηδ hH hg hterm hcancel hheight => ?_⟩
  have hη0 := hηδ.trans (min_le_left _ _)
  have hηq : η ≤ 1/4 := hηδ.trans (min_le_right _ _)
  have hS := hmass T p B Λ η hT hB hΛ hη hη0 hg hterm
  have hd := T.record_good_debt_small p B Λ η hB hΛ (by linarith) hg.1
  have hN : negativeMass (T.descend (exteriorLine p (j+1))).schedule ≤
      positiveMass (T.descend p).schedule-prefixMax (T.descend p).schedule+T.leftDebt p := by
    simpa only [exteriorLine,List.append_assoc,List.singleton_append] using (exterior_interval_debt T p j).2
  have hc : positiveMass (T.descend p).schedule-prefixMax (T.descend p).schedule ≤
      η*positiveMass (T.descend p).schedule := le_of_not_gt hcancel
  have hηS := mul_le_mul_of_nonneg_left hS hη
  have hBη : 0 ≤ η*B := mul_nonneg hη (by linarith)
  have hbase : negativeMass (T.descend (exteriorLine p (j+1))).schedule ≤
      (rho^2+2)*η*T.vertexValue p := by
    nlinarith only [hN,hc,hd,hηS,hBη]
  exact hbase.trans (by
    have hh := mul_le_mul_of_nonneg_left hheight (mul_nonneg (by positivity : (0:ℝ) ≤ rho^2+2) hη)
    nlinarith only [hh])

end
end SilverAudit.Bands
