-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CartesianWeights

namespace SilverAudit.Bands
open SignedIntervals
noncomputable section
set_option maxHeartbeats 2800000

theorem ScheduleTree.descend_append (T : ScheduleTree) (p q : List Bool) :
    (T.descend p).descend q=T.descend (p++q) := by
  induction p generalizing T with
  | nil => cases T <;> rfl
  | cons b p ih =>
    cases T with
    | leaf xs => cases q <;> rfl
    | node left v right => cases b <;> exact ih _

def terminalPathPadding (p : List Bool) (Λ : ℝ) : ℝ := if p.all id then Λ else 0

theorem terminalPathPadding_nonneg (p : List Bool) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    0 ≤ terminalPathPadding p Λ := by unfold terminalPathPadding; split_ifs <;> positivity

theorem terminalPathPadding_left (p : List Bool) (Λ : ℝ) : terminalPathPadding (p++[false]) Λ=0 := by
  simp [terminalPathPadding]

theorem terminalPathPadding_right (p : List Bool) (Λ : ℝ) :
    terminalPathPadding (p++[true]) Λ=terminalPathPadding p Λ := by
  simp [terminalPathPadding]

def ScheduleTree.paddedMass (T : ScheduleTree) (p : List Bool) (B Λ : ℝ) : ℝ :=
  prefixMax (T.descend p).schedule+B+terminalPathPadding p Λ

def ScheduleTree.splitGain (T : ScheduleTree) (p : List Bool) (B Λ : ℝ) : ℝ :=
  Silver.gain (T.paddedMass (p++[false]) B Λ) (T.paddedMass (p++[true]) B Λ)
    (T.vertexValue p-B) (T.paddedMass p B Λ)

def ScheduleTree.splitExcess (T : ScheduleTree) (p : List Bool) (B Λ : ℝ) : ℝ :=
  Silver.excess (T.paddedMass (p++[false]) B Λ) (T.paddedMass (p++[true]) B Λ)
    (T.vertexValue p-B) (T.paddedMass p B Λ)

/-- The signed padded split inequalities at every actual Cartesian vertex,
with the exact terminal-gap parameter on each chronological child. -/
theorem ScheduleTree.actual_split_masses (T : ScheduleTree) (p : List Bool) (B Λ : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hh : B < T.vertexValue p) :
    let a := T.paddedMass (p++[false]) B Λ
    let b := T.paddedMass (p++[true]) B Λ
    let t := T.vertexValue p-B
    let z := T.paddedMass p B Λ
    0 < a ∧ 0 < b ∧ 0 < t ∧ a ≤ z ∧ z ≤ a+b+t ∧
      a+b+t-z=min (drawdown (T.descend (p++[false])).schedule)
        (T.vertexValue p+prefixMax (T.descend (p++[true])).schedule) := by
  have hroot : (T.descend p).vertexValue []=T.vertexValue p := by simpa using T.descend_value p []
  cases htree : T.descend p with
  | leaf xs => simp only [htree,vertexValue] at hroot; linarith
  | node left q right =>
    have hq : q=T.vertexValue p := by simpa only [htree,vertexValue] using hroot
    have hleft : T.descend (p++[false])=left := by
      rw [← T.descend_append,htree]
      cases left <;> rfl
    have hright : T.descend (p++[true])=right := by
      rw [← T.descend_append,htree]
      cases right <;> rfl
    dsimp only
    simp only [paddedMass,hleft,hright,htree,ScheduleTree.schedule,
      terminalPathPadding_left,terminalPathPadding_right,add_zero,← hq]
    exact padded_split_masses left.schedule right.schedule q B (terminalPathPadding p Λ) hB
      (terminalPathPadding_nonneg p Λ hΛ) (by simpa only [hq] using hh)

theorem split_excess_nonneg (a b t z : ℝ) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (haz : a ≤ z) (hz : z ≤ a+b+t) : 0 ≤ Silver.excess a b t z := by
  obtain ⟨c,hc,C,hC,hbound⟩ := Silver.max_plus_excess
  have hcost : 0 ≤ min 1 ((Real.log (a/(Silver.rho*t)))^2+
      (Real.log (b/(Silver.rho*t)))^2+(a+b+t-z)/t) :=
    le_min zero_le_one (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (div_nonneg (sub_nonneg.mpr hz) ht.le))
  exact (mul_nonneg (mul_nonneg hc.le (Real.rpow_nonneg ht.le Silver.nu)) hcost).trans
    (hbound a b t z ha hb ht haz hz).1

theorem ScheduleTree.splitExcess_nonneg (T : ScheduleTree) (p : List Bool) (B Λ : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hh : B < T.vertexValue p) : 0 ≤ T.splitExcess p B Λ := by
  obtain ⟨ha,hb,ht,haz,hz,hdef⟩ := T.actual_split_masses p B Λ hB hΛ hh
  exact split_excess_nonneg _ _ _ _ ha hb ht haz hz

end
end SilverAudit.Bands
