-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.EffectiveGainBandData

namespace SilverAudit.Bands
open Silver
noncomputable section
set_option maxHeartbeats 4200000

def ScheduleTree.jointGoodVertices (T : ScheduleTree) (S : Finset (List Bool)) (B Λ η : ℝ) : Finset (List Bool) := by
  classical
  exact S.filter (fun p => T.IsJointGood p B Λ η)

/-- Finite effective-gain accounting: literal debt costs and signed absolute
gains pay for the pad-one effective gains with an explicit total pad error. -/
theorem effective_gain_set_budget : ∃ C δ c : ℝ,0<C ∧ 0<δ ∧ δ ≤ 1/4 ∧ 0<c ∧
    ∀ (T : ScheduleTree) (S : Finset (List Bool)) (B Λ η q A E P : ℝ),
      2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → 0 ≤ q →
      (∀ p ∈ S,T.IsGood p B Λ η ∧ B ≤ (T.vertexValue p-B)/4 ∧ B/(T.vertexValue p-B) ≤ q) →
      (∑ p ∈ S,T.effectiveWeight B p*|T.splitGain p B Λ|) ≤ A →
      (∑ p ∈ S,T.splitExcess p B Λ) ≤ E → (∑ p ∈ S,T.effectiveWeight B p) ≤ P →
      (∀ p ∈ S,T.splitDrop p B Λ ≤ coefficient*T.effectiveWeight B p*T.effectiveGain p Λ+
        C*η*T.effectiveWeight B p*(T.leftDebt p/(T.vertexValue p-B))+C*q*T.effectiveWeight B p) ∧
      (∑ p ∈ S,T.effectiveWeight B p*(T.leftDebt p/(T.vertexValue p-B))) ≤ E/c ∧
      (∑ p ∈ S,T.effectiveWeight B p*|T.effectiveGain p Λ|) ≤ A+2*(E/c)+16*q*P := by
  obtain ⟨C,δ,hC,hδ,hδq,hfinite⟩ := effective_gain_finite
  obtain ⟨c,hc,hdebt⟩ := good_debt_cost
  refine ⟨C,δ,c,hC,hδ,hδq,hc,fun T S B Λ η q A E P hB hΛ hη hηδ hq hgood hA hE hP => ?_⟩
  have hηhalf : η ≤ 1/2 := by linarith [hηδ.trans hδq]
  have hlocal := fun p hp => hfinite T p B Λ η hB hΛ hη hηδ (hgood p hp).1 (hgood p hp).2.1
  have hdebtSum : (∑ p ∈ S,T.effectiveWeight B p*(T.leftDebt p/(T.vertexValue p-B))) ≤ E/c := by
    apply (le_div_iff₀ hc).mpr
    have hsum := Finset.sum_le_sum (s:=S) (fun p hp => hdebt T p B Λ η hB hΛ hη hηhalf (hgood p hp).1)
    have heq : (∑ p ∈ S,c*T.effectiveWeight B p*(T.leftDebt p/(T.vertexValue p-B)))=
        c*(∑ p ∈ S,T.effectiveWeight B p*(T.leftDebt p/(T.vertexValue p-B))) := by
      simp only [mul_assoc,Finset.mul_sum]
    rw [heq] at hsum
    nlinarith only [hsum,hE]
  refine ⟨?_,hdebtSum,?_⟩
  · intro p hp
    have hpad := mul_le_mul_of_nonneg_left (hgood p hp).2.2 (mul_nonneg hC.le (T.effectiveWeight_nonneg B p))
    nlinarith only [(hlocal p hp).1,hpad]
  · have hterm : ∀ p ∈ S,T.effectiveWeight B p*|T.effectiveGain p Λ| ≤
        T.effectiveWeight B p*|T.splitGain p B Λ|+
          2*(T.effectiveWeight B p*(T.leftDebt p/(T.vertexValue p-B)))+16*q*T.effectiveWeight B p := by
      intro p hp
      have htri := abs_sub_le (T.effectiveGain p Λ) (T.splitGain p B Λ) 0
      simp only [sub_zero] at htri
      have hdiff := (hlocal p hp).2
      have hbound : |T.effectiveGain p Λ| ≤ |T.splitGain p B Λ|+
          2*(T.leftDebt p/(T.vertexValue p-B))+16*q := by nlinarith only [htri,hdiff,(hgood p hp).2.2]
      have hm := mul_le_mul_of_nonneg_left hbound (T.effectiveWeight_nonneg B p)
      nlinarith only [hm]
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hsum
    have hPscaled := mul_le_mul_of_nonneg_left hP (mul_nonneg (by norm_num : (0:ℝ)≤16) hq)
    linarith only [hsum,hA,hdebtSum,hPscaled]

end
end SilverAudit.Bands
