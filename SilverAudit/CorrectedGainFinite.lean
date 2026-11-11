-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GoodTerminalExclusion

namespace SilverAudit.Bands
open Silver
noncomputable section
set_option maxHeartbeats 4000000

def ScheduleTree.correctedGain (T : ScheduleTree) (p : List Bool) (B Λ : ℝ) : ℝ :=
  gain (T.paddedMass (p++[false]) B Λ) (T.paddedMass (p++[true]) B Λ)
    (T.vertexValue p-B-T.leftDebt p) (T.paddedMass p B Λ)

/-- Exact corrected-pivot split inequality with a relative debt error and
a gain of order eta, on the actual signed padded interval masses. -/
theorem corrected_gain_finite : ∃ C δ : ℝ,0<C ∧ 0<δ ∧ δ ≤ 1/4 ∧
    ∀ (T : ScheduleTree) (p : List Bool) (B Λ η : ℝ),2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ →
      T.IsGood p B Λ η →
      |T.correctedGain p B Λ| ≤ C*η ∧
      T.splitDrop p B Λ ≤ coefficient*T.effectiveWeight B p*T.correctedGain p B Λ+
        C*η*T.effectiveWeight B p*(T.leftDebt p/(T.vertexValue p-B)) ∧
      |T.correctedGain p B Λ-T.splitGain p B Λ| ≤ 2*(T.leftDebt p/(T.vertexValue p-B)) := by
  obtain ⟨G,δ0,hG,hδ0,hδhalf,hsmall⟩ := good_gain_small
  let H := G+2
  let C := H+coefficient*H+1
  let δ := min δ0 (1/4)
  have hH : 0<H := by dsimp [H]; linarith
  have hC : 0<C := by dsimp [C]; have := coefficient_positive; positivity
  have hHC : H ≤ C := by dsimp [C]; have := coefficient_positive; nlinarith
  have hcoefC : coefficient*H ≤ C := by dsimp [C]; linarith
  have hδ : 0<δ := lt_min hδ0 (by norm_num)
  refine ⟨C,δ,hC,hδ,min_le_right _ _,fun T p B Λ η hB hΛ hη hηδ hg => ?_⟩
  have hηquarter : η ≤ 1/4 := hηδ.trans (min_le_right _ _)
  have hηhalf : η ≤ 1/2 := by linarith
  let a := T.paddedMass (p++[false]) B Λ
  let b := T.paddedMass (p++[true]) B Λ
  let t := T.vertexValue p-B
  let z := T.paddedMass p B Λ
  let d := T.leftDebt p
  let w := t^nu
  let g := T.correctedGain p B Λ
  obtain ⟨ha,hb,ht,haz,hz,hdef⟩ := T.actual_split_masses p B Λ hB hΛ hg.1
  have hz0 : 0<z := ha.trans_le haz
  have hd0 : 0 ≤ d := T.leftDebt_nonneg p
  have hdebt : d ≤ η*t := T.good_debt_small p B Λ η hB hΛ hηhalf hg
  have hdhalf : d ≤ t/2 := by nlinarith only [hdebt,hηhalf,ht]
  have hdt : d<t := by linarith
  have ht' : 0<t-d := sub_pos.mpr hdt
  have hw : 0 ≤ w := Real.rpow_nonneg ht.le nu
  have hratio0 : 0 ≤ d/t := div_nonneg hd0 ht.le
  have hratioη : d/t ≤ η := (div_le_iff₀ ht).mpr hdebt
  have hlog := log_debt_ratio t d ht hd0 hdhalf
  have hgain := gain_debt_identity a b t z d ha hb ht hz0 hdt
  have horiginal : |gain a b t z| ≤ G*η :=
    hsmall η hη (hηδ.trans (min_le_left _ _)) (T.goodPivot p B Λ η hB hΛ hg)
  have hgainH : |g| ≤ H*η := by
    change |gain a b (t-d) z| ≤ H*η
    rw [hgain]
    have htri := abs_add_le (gain a b t z) (Real.log (1-d/t))
    dsimp only [H]
    nlinarith only [htri,horiginal,hlog,hratioη]
  have hdiff : |g-T.splitGain p B Λ| ≤ 2*(d/t) := by
    change |gain a b (t-d) z-gain a b t z| ≤ 2*(d/t)
    rw [hgain,add_sub_cancel_left]
    exact hlog
  have hpowers := power_debt_perturbation t d ht hd0 hdt.le
  have hpowerabs : |(t-d)^nu-w| ≤ w*(d/t) := by
    rw [abs_of_nonpos (by dsimp only [w]; linarith only [hpowers.1])]
    dsimp only [w]
    linarith only [hpowers.2]
  have hidentity : z=a+b+(t-d) := by
    have hh := T.good_debt_eq p B Λ η hB hΛ hηhalf hg
    change a+b+t-z=d at hh
    linarith
  have hE := excess_nonnegative a b (t-d) z ha hb ht' haz hidentity.le
  have hdrop : T.splitDrop p B Λ ≤ coefficient*(t-d)^nu*g := by
    change z^nu-a^nu-b^nu ≤ _
    unfold excess at hE
    change 0 ≤ a^nu+b^nu-z^nu+coefficient*(t-d)^nu*g at hE
    linarith only [hE]
  have hproduct : ((t-d)^nu-w)*g ≤ (w*(d/t))*(H*η) := by
    calc
      _ ≤ |((t-d)^nu-w)*g| := le_abs_self _
      _ = |(t-d)^nu-w| * |g| := abs_mul _ _
      _ ≤ _ := mul_le_mul hpowerabs hgainH (abs_nonneg g) (mul_nonneg hw hratio0)
  have hdelta : T.splitDrop p B Λ ≤ coefficient*w*g+coefficient*H*η*w*(d/t) := by
    have hm := mul_le_mul_of_nonneg_left hproduct coefficient_positive.le
    nlinarith only [hdrop,hm]
  have hweight : T.effectiveWeight B p=w := by
    unfold ScheduleTree.effectiveWeight
    rw [max_eq_left (sub_nonneg.mpr hg.1.le)]
  rw [hweight]
  have herrorC := mul_le_mul_of_nonneg_right hcoefC (mul_nonneg (mul_nonneg hη hw) hratio0)
  exact ⟨hgainH.trans (mul_le_mul_of_nonneg_right hHC hη),by nlinarith only [hdelta,herrorC],hdiff⟩

end
end SilverAudit.Bands
