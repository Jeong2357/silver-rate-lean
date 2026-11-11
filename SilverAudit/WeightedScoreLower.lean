-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CompleteScoreReindex

namespace SilverAudit.Transport
open Bands Tiles
open scoped Classical
noncomputable section
set_option maxHeartbeats 12000000

/-- Summing the actual complete scores preserves the binary main gain.
The absolute high-gain bonus absorbs all epsilon and depth/tolerance errors. -/
theorem weighted_complete_score_lower : ∃ E δ : ℝ,0<E ∧ 0<δ ∧
    ∀ (T : ScheduleTree) (A V : Finset (List Bool))
    (B Λ η u W c0 a ε rem Cw cstar : ℝ) (H : List Bool → ℝ),
    2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → 0 ≤ ε → 0 ≤ rem → 0 ≤ Cw → 0 ≤ cstar →
    E*((tileDepth u:ℝ)+2)*η ≤ 1 →
    (2*Cw+E+1)*(cstar+24)*(ε+((tileDepth u:ℝ)+2)*η) ≤ cstar →
    WeightsConclusion T A V B Λ η u W c0 a ε rem Cw H →
    let d := tileDepth u
    let R := V.filter (fun v => 0<H v)
    let I := selectedDescendants R (d+2)
    scoreMass d*(∑ b ∈ R,T.effectiveWeight B b*H b*T.effectiveGain b Λ)-
      ((2*Cw+E+1)*(1+16*cstar))*scoreMass d*rem*(∑ b ∈ I,T.effectiveWeight B b*|T.effectiveGain b Λ|) ≤
        ∑ v ∈ R,T.effectiveWeight B v*H v*completeScore T v d Λ cstar := by
  obtain ⟨E,δ,hE,hδ,happrox⟩ := weighted_ancestor_approximation
  refine ⟨E,δ,hE,hδ,?_⟩
  intro T A V B Λ η u W c0 a ε rem Cw cstar H hB hΛ hη hηδ hε hrem hCw hcstar hsmall hAbsorb hWeights
  dsimp only
  let d := tileDepth u
  let R := V.filter (fun v => 0<H v)
  let I := selectedDescendants R (d+2)
  let K := scoreMass d
  let E0 := 2*Cw+E+1
  let Err := E0*(1+16*cstar)
  let w := T.effectiveWeight B
  let G := fun b => T.effectiveGain b Λ
  obtain ⟨hIV,hAnc⟩ := weights_descendant_geometry T A V B Λ η u W c0 a ε rem Cw H hWeights
  have hPrec := happrox T A V B Λ η u W c0 a ε rem Cw H hB hΛ hη hηδ hε hrem hCw hsmall hWeights
  have hPoint : ∀ b ∈ I,K*w b*H b*G b-Err*K*rem*w b*|G b| ≤
      (∑ j ∈ Finset.range (d+3),depthCoefficient d j*w (ancestorPath b j)*H (ancestorPath b j))*G b+
        cstar*(∑ j ∈ Finset.range 3,w (ancestorPath b (d+j))*H (ancestorPath b (d+j)))*|G b| := by
    intro b hb
    have hbV := (Finset.mem_filter.mp (hIV hb)).1
    have hGamma : ∀ j : ℕ,j ≤ d+2 → 0 ≤ w (ancestorPath b j)*H (ancestorPath b j) := by
      intro j hj
      exact mul_nonneg (T.effectiveWeight_nonneg B _) (hWeights.bounds _ (Finset.mem_filter.mp (hAnc b hb j hj).2).1).1
    have hh := depth_score_compensation d (fun j => w (ancestorPath b j)*H (ancestorPath b j)) E0 (w b) (H b)
      (ε+((d:ℝ)+2)*η) rem cstar (G b) hGamma (by dsimp only [E0]; positivity)
      (T.effectiveWeight_nonneg B b) (hWeights.bounds b hbV).1 (by positivity) hrem hcstar hAbsorb
      (fun j hj => hPrec b hb j hj)
    simpa only [K,Err,mul_assoc] using hh
  have hScore := complete_score_reindex T A V B Λ η u W c0 a ε rem Cw cstar H hWeights
  have hSum := Finset.sum_le_sum hPoint
  have hLeft : (∑ b ∈ I,(K*w b*H b*G b-Err*K*rem*w b*|G b|))=
      K*(∑ b ∈ I,w b*H b*G b)-Err*K*rem*(∑ b ∈ I,w b*|G b|) := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro b hb <;> ring
  rw [hLeft,← hScore] at hSum
  have hRI : R ⊆ I := selectedDescendants_roots R (d+2)
  have hEqual : (∑ b ∈ R,w b*H b*G b)=∑ b ∈ I,w b*H b*G b := by
    apply Finset.sum_subset hRI
    intro b hb hbR
    have hbV := (Finset.mem_filter.mp (hIV hb)).1
    have hp : ¬0<H b := fun hp => hbR (Finset.mem_filter.mpr ⟨hbV,hp⟩)
    have hz : H b=0 := le_antisymm (le_of_not_gt hp) (hWeights.bounds b hbV).1
    simp only [hz,mul_zero,zero_mul]
  rw [← hEqual] at hSum
  exact hSum

end
end SilverAudit.Transport
