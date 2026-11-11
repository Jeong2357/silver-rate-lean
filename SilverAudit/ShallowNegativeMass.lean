-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ShallowSchedule

namespace SilverAudit.Shallow
open Silver Bands SignedIntervals
noncomputable section
set_option maxHeartbeats 4200000

/-- The whole signed left interval has vanishing negative mass relative
to the actual tapered-arc scale rRL. This supplies the small-debt premise
of the uniform source-norm choice directly from joint goodness and the
absence of cancellation at the actual root. -/
theorem shallow_left_negative_mass : ∃ C δ : ℝ,0<C ∧ 0<δ ∧ δ ≤ 1/2 ∧
    ∀ (T : ScheduleTree) (p : List Bool) (B Λ η : ℝ),
      T.Cartesian → 2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ →
      T.IsJointGood p B Λ η → T.IsGood (p++[false]) B Λ η → T.IsGood (p++[true]) B Λ η →
      terminalPathPadding p Λ=0 → ¬T.Cancels p η →
      B/(T.vertexValue p-B) ≤ η → B/(T.vertexValue (p++[false])-B) ≤ η →
      B/(T.vertexValue (p++[true])-B) ≤ η →
      negativeMass (T.descend (p++[false])).schedule/T.intervalMass ((p++[true])++[false]) ≤ C*η := by
  obtain ⟨E,δ0,hE,hδ0,hδhalf,hclocks⟩ := actual_good_shallow_clocks
  obtain ⟨δm,hδm,hmass⟩ := good_positive_mass_upper
  let δ := min δ0 (min δm (1/(2*E)))
  let C := 4*(rho^2+2)
  have hC : 0<C := by dsimp [C]; positivity
  have hδ : 0<δ := lt_min hδ0 (lt_min hδm (div_pos (by norm_num) (by positivity)))
  refine ⟨C,δ,hC,hδ,(min_le_left _ _).trans hδhalf,
    fun T p B Λ η hT hB hΛ hη hηδ hp hL hR hterm hcancel hpad hpadL hpadR => ?_⟩
  have hη0 := hηδ.trans (min_le_left _ _)
  have hηm := hηδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηhalf : η ≤ 1/2 := hη0.trans hδhalf
  have hEη : E*η ≤ 1/2 := by
    have hh := (le_div_iff₀ (by positivity : 0<2*E)).mp (hηδ.trans ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith only [hh]
  let t := T.vertexValue p-B
  let M := T.intervalMass ((p++[true])++[false])
  have ht : 0<t := sub_pos.mpr hp.1.1
  have hM : 0<M := by
    dsimp only [M,ScheduleTree.intervalMass]
    linarith [prefixMax_nonneg (T.descend ((p++[true])++[false])).schedule]
  have hclock := hclocks T p B Λ η hB hΛ hη hη0 hp.1 hL hR hterm hpad hpadL hpadR 4
  change |M/t-1| ≤ E*η at hclock
  have hMratio : 1/2 ≤ M/t := by linarith only [(abs_le.mp hclock).1,hEη]
  have hMbound := (le_div_iff₀ ht).mp hMratio
  have hBbound := (div_le_iff₀ ht).mp hpad
  have hηt := mul_le_mul_of_nonneg_right hηhalf ht.le
  have hheight : T.vertexValue p ≤ 4*M := by
    dsimp only [t] at hMbound hBbound hηt
    linarith only [hMbound,hBbound,hηt,hM]
  have hS := hmass T p B Λ η hT hB hΛ hη hηm hp hterm
  have hd := T.record_good_debt_small p B Λ η hB hΛ (by linarith) hp.1
  have hN : negativeMass (T.descend (p++[false])).schedule ≤
      positiveMass (T.descend p).schedule-prefixMax (T.descend p).schedule+T.leftDebt p := by
    simpa only [List.replicate_zero,List.append_nil] using (exterior_interval_debt T p 0).2
  have hcancel' : positiveMass (T.descend p).schedule-prefixMax (T.descend p).schedule ≤
      η*positiveMass (T.descend p).schedule := le_of_not_gt hcancel
  have hSη := mul_le_mul_of_nonneg_left hS hη
  have hBη : 0 ≤ η*B := mul_nonneg hη (by linarith)
  have hbase : negativeMass (T.descend (p++[false])).schedule ≤ (rho^2+2)*η*T.vertexValue p := by
    nlinarith only [hN,hcancel',hSη,hd,hBη]
  have hscale := mul_le_mul_of_nonneg_left hheight (mul_nonneg (by positivity : (0:ℝ) ≤ rho^2+2) hη)
  apply (div_le_iff₀ hM).mpr
  dsimp only [C]
  nlinarith only [hbase,hscale]

end
end SilverAudit.Shallow
