-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.FrontierNegativeBudget

namespace SilverAudit.Bands
open Silver SignedIntervals
noncomputable section
set_option maxHeartbeats 3400000

theorem logarithmic_mass_deficit_lower (S m B η : ℝ) (hB : 0<B) (hSB : B ≤ S)
    (hm : 0 ≤ m) (hη : 0 ≤ η) (hcancel : η*S ≤ S-m) :
    η/2 ≤ Real.log ((S+B)/(m+B)) := by
  have hnum : 0<S+B := by linarith
  have hden : 0<m+B := by linarith
  have hmη := mul_le_mul_of_nonneg_left hSB hη
  have hfrac : (m+B)/(S+B) ≤ 1-η/2 := (div_le_iff₀ hnum).mpr (by nlinarith)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hden hnum)
  rw [Real.log_div hden.ne' hnum.ne'] at hlog
  rw [Real.log_div hnum.ne' hden.ne']
  linarith only [hfrac,hlog]

/-- A nonterminal joint-good interval with substantial signed cancellation
has a fixed logarithmic mass-deficit cost. The existing negative-mass
integral therefore pays for such intervals directly. -/
theorem cancellation_mass_cost (T : ScheduleTree) (hT : T.Cartesian) (p : List Bool) (B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : 0 ≤ η) (hηq : η ≤ 1/4)
    (hg : T.IsJointGood p B Λ η) (hterm : terminalPathPadding p Λ=0)
    (hpad : B ≤ (T.vertexValue p-B)/4)
    (hcancel : η*positiveMass (T.descend p).schedule ≤ positiveMass (T.descend p).schedule-prefixMax (T.descend p).schedule) :
    η/2 ≤ T.frontierNegativeTerm p B Λ := by
  let S := positiveMass (T.descend p).schedule
  let m := prefixMax (T.descend p).schedule
  let t := T.vertexValue p-B
  have ht : 0<t := sub_pos.mpr hg.1.1
  have hgP : T.positivePart.IsGood p B Λ η := hg.2
  have hchild := T.positivePart.good_child_mass_lower p false B Λ η hB hΛ hη hηq hgP
  rw [T.positivePart_value_eq hT p] at hchild
  have hparent := (T.positivePart.actual_split_masses p B Λ hB hΛ hgP.1).2.2.2.1
  have hmasses : t ≤ S+B := by
    have hh := hchild.trans hparent
    rw [T.positivePart_mass p B Λ,hterm,add_zero] at hh
    exact hh
  change B ≤ t/4 at hpad
  have hSB : B ≤ S := by nlinarith only [hmasses,hpad,ht,hB]
  have hcost := logarithmic_mass_deficit_lower S m B η (by linarith) hSB
    (prefixMax_nonneg _) hη hcancel
  unfold ScheduleTree.frontierNegativeTerm
  rw [hterm,add_zero,add_zero]
  exact hcost

end
end SilverAudit.Bands
