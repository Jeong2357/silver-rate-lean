-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TileBoundaryRatios

namespace SilverAudit.Tiles
open Silver Bands SignedIntervals
noncomputable section
set_option maxHeartbeats 5400000

theorem positivePart_intervalMass (T : ScheduleTree) (p : List Bool) :
    T.positivePart.intervalMass p=1+positiveMass (T.descend p).schedule := by
  unfold ScheduleTree.intervalMass
  rw [T.positivePart_descend,ScheduleTree.positivePart_schedule,prefixMax_positive_part]

theorem descendant_positive_mass_le (T : ScheduleTree) (a : List Bool) :
    positiveMass (T.descend a).schedule ≤ positiveMass T.schedule := by
  induction a generalizing T with
  | nil => simp only [ScheduleTree.descend_nil,le_refl]
  | cons b a ih =>
    cases T with
    | leaf xs =>
      change 0 ≤ positiveMass xs
      exact positiveMass_nonneg xs
    | node left q right =>
      have heq : positiveMass (ScheduleTree.node left q right).schedule=
          positiveMass left.schedule+positiveMass [q]+positiveMass right.schedule := by
        change positiveMass (left.schedule++([q]++right.schedule))=_
        rw [positiveMass_append,positiveMass_append]
        ring
      have hq := positiveMass_nonneg [q]
      have hl := positiveMass_nonneg left.schedule
      have hr := positiveMass_nonneg right.schedule
      cases b
      · have hh := ih left
        change positiveMass (left.descend a).schedule ≤ _
        rw [heq]
        linarith only [hh,hq,hr]
      · have hh := ih right
        change positiveMass (right.descend a).schedule ≤ _
        rw [heq]
        linarith only [hh,hq,hl]

theorem right_descendant_mass (T : ScheduleTree) (p a : List Bool) :
    T.intervalMass ((p++[true])++a) ≤ 1+positiveMass (T.descend (p++[true])).schedule := by
  have hh := descendant_positive_mass_le (T.descend (p++[true])) a
  rw [T.descend_append] at hh
  unfold ScheduleTree.intervalMass
  linarith only [hh,prefixMax_le_positiveMass (T.descend ((p++[true])++a)).schedule]

theorem joint_good_right_mass_bound (T : ScheduleTree) (p : List Bool) (B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : 0 ≤ η) (hηhalf : η ≤ 1/2)
    (hg : T.IsJointGood p B Λ η) (hterm : terminalPathPadding p Λ=0)
    (hpad : B/(T.vertexValue p-B) ≤ η) :
    1+positiveMass (T.descend (p++[true])).schedule ≤
      (rho+(2*rho+1)*η)*T.vertexValue p := by
  have hp : 0<T.vertexValue p := by linarith [hg.1.1]
  have hvalue : T.positivePart.vertexValue p=T.vertexValue p := by
    rw [T.positivePart_vertexValue,max_eq_left hp.le]
  have hr := good_virtual_mass_ratios T.positivePart p B Λ η hB hΛ hη hηhalf hg.2 hterm
  dsimp only at hr
  rw [hvalue] at hr
  have hmass : T.positivePart.intervalMass (p++[true])/(T.vertexValue p-B) ≤ rho+(2*rho+1)*η := by
    linarith only [(abs_le.mp (hr.1 true)).2,hpad]
  have hm := (div_le_iff₀ (sub_pos.mpr hg.1.1)).mp hmass
  have hcoef : 0 ≤ rho+(2*rho+1)*η := by nlinarith [rho_positive]
  rw [← positivePart_intervalMass T (p++[true])]
  exact hm.trans (mul_le_mul_of_nonneg_left (show T.vertexValue p-B ≤ T.vertexValue p by linarith) hcoef)

theorem exterior_debt_fraction (T : ScheduleTree) (p : List Bool) (B Λ η debt : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : 0 ≤ η) (hηhalf : η ≤ 1/2)
    (hg : T.IsGood p B Λ η) (hpad : B/(T.vertexValue p-B) ≤ η)
    (hdebt : debt ≤ T.leftDebt p) : (1+debt)/T.vertexValue p ≤ 2*η := by
  have hp : 0<T.vertexValue p := by linarith [hg.1]
  have hBpad := (div_le_iff₀ (sub_pos.mpr hg.1)).mp hpad
  have hd := T.record_good_debt_small p B Λ η hB hΛ (by linarith) hg
  apply (div_le_iff₀ hp).mpr
  calc
    1+debt ≤ 2*η*(T.vertexValue p-B) := by nlinarith only [hB,hBpad,hdebt,hd]
    _ ≤ _ := mul_le_mul_of_nonneg_left (show T.vertexValue p-B ≤ T.vertexValue p by linarith) (by positivity)

end
end SilverAudit.Tiles
