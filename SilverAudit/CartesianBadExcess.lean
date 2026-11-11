-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CartesianGoodEdges

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 2800000

/-- Every actual nongood split has a quantitative excess cost at its own
weight, with a constant independent of the schedule and scale. -/
theorem cartesian_bad_excess : ∃ c > 0,∀ (T : ScheduleTree) (p : List Bool) (B Λ η : ℝ),
    2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ 1 → B < T.vertexValue p → ¬ T.IsGood p B Λ η →
    c*η^2*T.effectiveWeight B p ≤ T.splitExcess p B Λ := by
  obtain ⟨c,hc,C,hC,hstable⟩ := Silver.max_plus_excess
  refine ⟨c,hc,fun T p B Λ η hB hΛ hη hη1 hstep hbad => ?_⟩
  let a := T.paddedMass (p++[false]) B Λ
  let b := T.paddedMass (p++[true]) B Λ
  let t := T.vertexValue p-B
  let z := T.paddedMass p B Λ
  let l := (Real.log (a/(Silver.rho*t)))^2+(Real.log (b/(Silver.rho*t)))^2
  let d := a+b+t-z
  obtain ⟨ha,hb,ht,haz,hz,hdef⟩ := T.actual_split_masses p B Λ hB hΛ hstep
  have hl : 0 ≤ l := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hd : 0 ≤ d := sub_nonneg.mpr hz
  have hηsq : η^2 ≤ η := by nlinarith
  have hcost : η^2 ≤ l+d/t := by
    by_contra hn
    have hs : l+d/t<η^2 := lt_of_not_ge hn
    have hdiv := div_nonneg hd (show 0 ≤ t from ht.le)
    have hlog : l ≤ η^2 := by linarith
    have hsmall : d ≤ η*t := (div_le_iff₀ ht).mp (by linarith)
    exact hbad ⟨hstep,hlog,hsmall⟩
  have hmin : η^2 ≤ min 1 (l+d/t) := le_min (by nlinarith) hcost
  have hp : 0 ≤ c*t^Silver.nu := mul_nonneg hc.le (Real.rpow_nonneg ht.le _)
  have hm := mul_le_mul_of_nonneg_left hmin hp
  have hb' := (hstable a b t z ha hb ht haz hz).1
  have hweight : T.effectiveWeight B p=t^Silver.nu := by
    unfold ScheduleTree.effectiveWeight
    rw [max_eq_left (sub_nonneg.mpr hstep.le)]
  rw [hweight]
  dsimp only [ScheduleTree.splitExcess]
  have hh := hm.trans hb'
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hh

theorem cartesian_gain_abs_control : ∃ C > 0,∀ (T : ScheduleTree) (p : List Bool) (B Λ : ℝ),
    2 ≤ B → 0 ≤ Λ → B < T.vertexValue p →
    T.effectiveWeight B p*|T.splitGain p B Λ| ≤ C*(T.effectiveWeight B p+T.splitExcess p B Λ) := by
  obtain ⟨c,hc,C,hC,hbound⟩ := Silver.max_plus_excess
  refine ⟨C,hC,fun T p B Λ hB hΛ hstep => ?_⟩
  obtain ⟨ha,hb,ht,haz,hz,hdef⟩ := T.actual_split_masses p B Λ hB hΛ hstep
  let w := (T.vertexValue p-B)^Silver.nu
  have hwp : 0 < w := Real.rpow_pos_of_pos ht _
  have hgain := (hbound _ _ _ _ ha hb ht haz hz).2
  have hm := mul_le_mul_of_nonneg_left hgain hwp.le
  have hid : w*(C*(1+T.splitExcess p B Λ/w))=C*(w+T.splitExcess p B Λ) := by
    field_simp [hwp.ne'] <;> ring
  change w*|T.splitGain p B Λ| ≤ w*(C*(1+T.splitExcess p B Λ/w)) at hm
  rw [hid] at hm
  simpa only [ScheduleTree.effectiveWeight,max_eq_left (sub_nonneg.mpr hstep.le),w] using hm

end
end SilverAudit.Bands
