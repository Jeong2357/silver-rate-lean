-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.WeightedScoreLower

namespace SilverAudit.Transport
open Bands Tiles
open scoped Classical
noncomputable section
set_option maxHeartbeats 12000000

/-- The complete finite band-final estimate. Both remaining analytic inputs
are the already proved actual tile-score and weighted effective-gain bounds. -/
theorem finite_band_final : ∃ E δ : ℝ,0<E ∧ 0<δ ∧
    ∀ (T : ScheduleTree) (A V : Finset (List Bool))
    (B Λ η u W c0 a ε rem Cw cstar Ct Cg : ℝ) (H : List Bool → ℝ),
    2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → 0 ≤ ε → 0 ≤ rem → 0 ≤ Cw → 0 ≤ cstar →
    E*((tileDepth u:ℝ)+2)*η ≤ 1 →
    (2*Cw+E+1)*(cstar+24)*(ε+((tileDepth u:ℝ)+2)*η) ≤ cstar →
    WeightsConclusion T A V B Λ η u W c0 a ε rem Cw H →
    (∑ v ∈ A,T.effectiveWeight B v*max (completeScore T v (tileDepth u) Λ cstar) 0) ≤ Ct*W →
    (∑ v ∈ T.jointGoodVertices V B Λ η,T.effectiveWeight B v*|T.effectiveGain v Λ|) ≤ Cg*W →
    (∑ v ∈ V,T.splitDrop v B Λ) ≤
      (Silver.coefficient*Ct/scoreMass (tileDepth u)+
        (Silver.coefficient*(2*Cw+E+1)*(1+16*cstar)*Cg+Cw)*rem+
        Cw*(u^(-c0)+u^(-a)))*W := by
  obtain ⟨E,δ,hE,hδ,hLower⟩ := weighted_complete_score_lower
  refine ⟨E,δ,hE,hδ,?_⟩
  intro T A V B Λ η u W c0 a ε rem Cw cstar Ct Cg H hB hΛ hη hηδ hε hrem hCw hcstar hsmall hAbsorb hWeights hTiles hGains
  let d := tileDepth u
  let K := scoreMass d
  let R := V.filter (fun v => 0<H v)
  let I := selectedDescendants R (d+2)
  let w := T.effectiveWeight B
  let G := fun v => T.effectiveGain v Λ
  let Err := (2*Cw+E+1)*(1+16*cstar)
  have hK : 0<K := scoreMass_positive d
  have hErr : 0 ≤ Err := by dsimp only [Err]; positivity
  have hLower' := hLower T A V B Λ η u W c0 a ε rem Cw cstar H hB hΛ hη hηδ hε hrem hCw hcstar hsmall hAbsorb hWeights
  have hRA : R ⊆ A := fun v hv => hWeights.selected v (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2
  have hIV := (weights_descendant_geometry T A V B Λ η u W c0 a ε rem Cw H hWeights).1
  have hAbsGain : (∑ b ∈ I,w b*|G b|) ≤ Cg*W :=
    (Finset.sum_le_sum_of_subset_of_nonneg hIV
      (fun b hb hn => mul_nonneg (T.effectiveWeight_nonneg B b) (abs_nonneg _))).trans hGains
  have hScore : (∑ v ∈ R,w v*H v*completeScore T v d Λ cstar) ≤ Ct*W := by
    have hpoint : ∀ v ∈ R,w v*H v*completeScore T v d Λ cstar ≤ w v*max (completeScore T v d Λ cstar) 0 := by
      intro v hv
      have hvV := (Finset.mem_filter.mp hv).1
      have hH := hWeights.bounds v hvV
      have h1 := mul_le_mul_of_nonneg_left (le_max_left (completeScore T v d Λ cstar) 0) hH.1
      have h2 := mul_le_mul_of_nonneg_right hH.2 (le_max_right (completeScore T v d Λ cstar) 0)
      have hh : H v*completeScore T v d Λ cstar ≤ max (completeScore T v d Λ cstar) 0 := by
        nlinarith only [h1,h2]
      have h3 := mul_le_mul_of_nonneg_left hh (T.effectiveWeight_nonneg B v)
      nlinarith only [h3]
    exact (Finset.sum_le_sum hpoint).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg hRA
        (fun v hv hn => mul_nonneg (T.effectiveWeight_nonneg B v) (le_max_right _ _))).trans hTiles)
  have hAbsScale := mul_le_mul_of_nonneg_left hAbsGain (mul_nonneg (mul_nonneg hErr hK.le) hrem)
  have hActive : K*(∑ b ∈ R,w b*H b*G b) ≤ Ct*W+Err*K*rem*(Cg*W) := by
    change K*(∑ b ∈ R,w b*H b*G b)-Err*K*rem*(∑ b ∈ I,w b*|G b|) ≤
      (∑ v ∈ R,w v*H v*completeScore T v d Λ cstar) at hLower'
    nlinarith only [hLower',hScore,hAbsScale]
  have hDiv := mul_le_mul_of_nonneg_left hActive (inv_nonneg.mpr hK.le)
  have hLeft : K⁻¹*(K*(∑ b ∈ R,w b*H b*G b))=∑ b ∈ R,w b*H b*G b := by field_simp
  have hRight : K⁻¹*(Ct*W+Err*K*rem*(Cg*W))=Ct*W/K+Err*Cg*W*rem := by
    field_simp <;> ring
  rw [hLeft,hRight] at hDiv
  have hDivCf := mul_le_mul_of_nonneg_left hDiv Silver.coefficient_positive.le
  have hDivEq : Silver.coefficient*(Ct*W/K+Err*Cg*W*rem)=
      (Silver.coefficient*Ct/K+Silver.coefficient*Err*Cg*rem)*W := by ring
  rw [hDivEq] at hDivCf
  have hPower := hWeights.power_kept
  dsimp only [Err,K,d,w,G,R] at hDivCf
  nlinarith only [hPower,hDivCf]

end
end SilverAudit.Transport
