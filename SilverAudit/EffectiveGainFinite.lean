-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GainPaddingShift

namespace SilverAudit.Bands
open Silver SignedIntervals
noncomputable section
set_option maxHeartbeats 4000000

/-- Literal effective gain after removing the left debt, with pad one. -/
def ScheduleTree.effectiveGain (T : ScheduleTree) (p : List Bool) (Λ : ℝ) : ℝ :=
  T.correctedGain p 1 Λ

theorem ScheduleTree.paddedMass_pad_one (T : ScheduleTree) (p : List Bool) (B Λ : ℝ) :
    T.paddedMass p 1 Λ=T.paddedMass p B Λ-(B-1) := by
  unfold ScheduleTree.paddedMass
  ring

theorem ScheduleTree.effectiveGain_nonterminal (T : ScheduleTree) (p : List Bool) (Λ : ℝ)
    (hterm : terminalPathPadding p Λ=0) :
    T.effectiveGain p Λ=Real.log
      ((T.vertexValue p-1-T.leftDebt p)*(prefixMax (T.descend p).schedule+1)/
        ((prefixMax (T.descend (p++[false])).schedule+1)*(prefixMax (T.descend (p++[true])).schedule+1))) := by
  unfold ScheduleTree.effectiveGain ScheduleTree.correctedGain gain ScheduleTree.paddedMass
  rw [terminalPathPadding_left,terminalPathPadding_right,hterm]
  simp only [add_zero]

/-- The source effective-gain pointwise inequality, with the pad error
expressed exactly as B/t before applying the exponential band estimate. -/
theorem effective_gain_finite : ∃ C δ : ℝ,0<C ∧ 0<δ ∧ δ ≤ 1/4 ∧
    ∀ (T : ScheduleTree) (p : List Bool) (B Λ η : ℝ),2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ →
      T.IsGood p B Λ η → B ≤ (T.vertexValue p-B)/4 →
      T.splitDrop p B Λ ≤ coefficient*T.effectiveWeight B p*T.effectiveGain p Λ+
        C*η*T.effectiveWeight B p*(T.leftDebt p/(T.vertexValue p-B))+
        C*T.effectiveWeight B p*(B/(T.vertexValue p-B)) ∧
      |T.effectiveGain p Λ-T.splitGain p B Λ| ≤
        2*(T.leftDebt p/(T.vertexValue p-B))+16*(B/(T.vertexValue p-B)) := by
  obtain ⟨C0,δ,hC0,hδ,hδquarter,hcorrect⟩ := corrected_gain_finite
  let C := C0+16*coefficient+1
  have hC : 0<C := by dsimp [C]; have := coefficient_positive; positivity
  have hC0C : C0 ≤ C := by dsimp [C]; have := coefficient_positive; linarith
  have h16C : 16*coefficient ≤ C := by dsimp [C]; linarith
  refine ⟨C,δ,hC,hδ,hδquarter,fun T p B Λ η hB hΛ hη hηδ hg hpad => ?_⟩
  have hηq : η ≤ 1/4 := hηδ.trans hδquarter
  let a := T.paddedMass (p++[false]) B Λ
  let b := T.paddedMass (p++[true]) B Λ
  let t := T.vertexValue p-B
  let z := T.paddedMass p B Λ
  let d := T.leftDebt p
  let v := t-d
  let s := B-1
  have ht : 0<t := sub_pos.mpr hg.1
  have ha : t ≤ a := T.good_child_mass_lower p false B Λ η hB hΛ hη hηq hg
  have hb : t ≤ b := T.good_child_mass_lower p true B Λ η hB hΛ hη hηq hg
  have haz := (T.actual_split_masses p B Λ hB hΛ hg.1).2.2.2.1
  have hz : t ≤ z := ha.trans haz
  have hd : d ≤ η*t := T.good_debt_small p B Λ η hB hΛ (by linarith) hg
  have hv : t/2 ≤ v := by dsimp only [v]; nlinarith only [hd,hηq,ht]
  have hs : |s| ≤ B := by rw [abs_of_nonneg (by dsimp [s]; linarith)]; dsimp only [s]; linarith
  have hshift := gain_padding_shift t B a b v z s ht (by linarith) hpad (by linarith) (by linarith) hv (by linarith) hs
  have hgain1 : T.effectiveGain p Λ=gain (a-s) (b-s) (v+s) (z-s) := by
    unfold ScheduleTree.effectiveGain ScheduleTree.correctedGain
    rw [T.paddedMass_pad_one (p++[false]) B Λ,T.paddedMass_pad_one (p++[true]) B Λ,T.paddedMass_pad_one p B Λ]
    congr 1
    dsimp only [v,s,t,d]
    ring
  have hshift' : |T.effectiveGain p Λ-T.correctedGain p B Λ| ≤ 16*(B/t) := by
    rw [hgain1]
    change |gain (a-s) (b-s) (v+s) (z-s)-gain a b v z| ≤ _
    simpa only [mul_div_assoc] using hshift
  have hbase := hcorrect T p B Λ η hB hΛ hη hηδ hg
  have hweight : 0 ≤ T.effectiveWeight B p := T.effectiveWeight_nonneg B p
  have hratio0 : 0 ≤ d/t := div_nonneg (T.leftDebt_nonneg p) ht.le
  have hpad0 : 0 ≤ B/t := div_nonneg (by linarith) ht.le
  have hupper : T.correctedGain p B Λ ≤ T.effectiveGain p Λ+16*(B/t) := by linarith [(abs_le.mp hshift').1]
  have hscaled := mul_le_mul_of_nonneg_left hupper (mul_nonneg coefficient_positive.le hweight)
  have herror := mul_le_mul_of_nonneg_right hC0C (mul_nonneg (mul_nonneg hη hweight) hratio0)
  have hpaderr := mul_le_mul_of_nonneg_right h16C (mul_nonneg hweight hpad0)
  refine ⟨by nlinarith only [hbase.2.1,hscaled,herror,hpaderr],?_⟩
  have htri := abs_add_le (T.effectiveGain p Λ-T.correctedGain p B Λ)
    (T.correctedGain p B Λ-T.splitGain p B Λ)
  have heq : T.effectiveGain p Λ-T.correctedGain p B Λ+
      (T.correctedGain p B Λ-T.splitGain p B Λ)=T.effectiveGain p Λ-T.splitGain p B Λ := by ring
  rw [heq] at htri
  change |T.effectiveGain p Λ-T.splitGain p B Λ| ≤ 2*(d/t)+16*(B/t)
  linarith only [htri,hshift',hbase.2.2]

end
end SilverAudit.Bands
