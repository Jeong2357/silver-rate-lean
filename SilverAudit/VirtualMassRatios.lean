-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ShallowPhysicalNorm

namespace SilverAudit.Bands
open Silver SignedIntervals
noncomputable section
set_option maxHeartbeats 3600000

theorem ScheduleTree.intervalMass_without_padding (T : ScheduleTree) (p : List Bool) (B Λ : ℝ)
    (hterm : terminalPathPadding p Λ=0) :
    T.intervalMass p=T.paddedMass p B Λ-(B-1) := by
  unfold ScheduleTree.intervalMass ScheduleTree.paddedMass
  rw [hterm]
  ring

theorem subtract_padding_ratio_error (m z t B R E : ℝ) (ht : 0<t) (hB : 2 ≤ B)
    (hm : m=z-(B-1)) (hz : |z/t-R| ≤ E) : |m/t-R| ≤ E+B/t := by
  have hpad : |(B-1)/t| ≤ B/t := by
    rw [abs_of_nonneg (div_nonneg (by linarith) ht.le)]
    exact div_le_div_of_nonneg_right (by linarith) ht.le
  have heq : m/t-R=(z/t-R)-(B-1)/t := by rw [hm]; ring
  rw [heq]
  have hh := abs_add_le (z/t-R) (-((B-1)/t))
  rw [abs_neg,← sub_eq_add_neg] at hh
  linarith only [hh,hz,hpad]

/-- The exact pad-one masses and debt-corrected pivots used by shallow
and complete tiles approach their silver reference ratios. The error
retains the explicit exponentially small B/t term. -/
theorem good_virtual_mass_ratios (T : ScheduleTree) (p : List Bool) (B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : 0 ≤ η) (hηh : η ≤ 1/2)
    (hg : T.IsGood p B Λ η) (hterm : terminalPathPadding p Λ=0) :
    let t := T.vertexValue p-B
    (∀ b : Bool,|T.intervalMass (p++[b])/t-rho| ≤ 2*rho*η+B/t) ∧
      |T.intervalMass p/t-rho^2| ≤ goodMassConstant*η+B/t ∧
      |T.virtualPivot p/t-1| ≤ η+B/t := by
  let t := T.vertexValue p-B
  have ht : 0<t := sub_pos.mpr hg.1
  let P := T.goodPivot p B Λ η hB hΛ hg
  have hmass := good_parent_mass P.a P.b P.t P.z P.ell η P.a_positive P.b_positive P.scale_positive
    hη (by linarith) P.log_bound ⟨P.deficit_nonnegative,P.deficit_small⟩ P.parent_identity
  refine ⟨?_,?_,?_⟩
  · intro b
    apply subtract_padding_ratio_error _ _ t B rho (2*rho*η) ht hB
    · apply T.intervalMass_without_padding
      cases b
      · exact terminalPathPadding_left p Λ
      · rw [terminalPathPadding_right,hterm]
    · cases b
      · exact hmass.1
      · exact hmass.2.1
  · exact subtract_padding_ratio_error _ _ t B (rho^2) (goodMassConstant*η) ht hB
      (T.intervalMass_without_padding p B Λ hterm) hmass.2.2
  · have hd := T.record_good_debt_small p B Λ η hB hΛ (by linarith) hg
    have hdq : T.leftDebt p/t ≤ η := (div_le_iff₀ ht).mpr hd
    have hd0 : 0 ≤ T.leftDebt p/t := div_nonneg (T.leftDebt_nonneg p) ht.le
    have hp0 : 0 ≤ (B-1)/t := div_nonneg (by linarith) ht.le
    have hpB : (B-1)/t ≤ B/t := div_le_div_of_nonneg_right (by linarith) ht.le
    have heq : T.virtualPivot p/t-1=(B-1)/t-T.leftDebt p/t := by
      dsimp only [t,ScheduleTree.virtualPivot]
      field_simp [ne_of_gt (sub_pos.mpr hg.1)]
      <;> ring
    rw [heq]
    have hh := abs_add_le ((B-1)/t) (-T.leftDebt p/t)
    rw [neg_div,abs_neg,abs_of_nonneg hp0,abs_of_nonneg hd0] at hh
    change |(B-1)/t-T.leftDebt p/t| ≤ (B-1)/t+T.leftDebt p/t at hh
    linarith only [hh,hdq,hpB]

end
end SilverAudit.Bands
