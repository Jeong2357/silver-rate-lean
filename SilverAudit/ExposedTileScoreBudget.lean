-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ExposureCorrectionIntegral

namespace SilverAudit.Tiles
open Bands SignedIntervals MeasureTheory
noncomputable section
set_option maxHeartbeats 7000000

/-- Finite weighted tile-score estimate. The inputs are the already
proved source band, exterior-debt and gain-integral budgets, together
with the defining exposure condition for the admissible set. -/
theorem exposed_tile_score_budget : ∃ δ : ℝ,0<δ ∧
    ∀ (T : ScheduleTree) (Outer A : Finset (List Bool)) (u B Λ η L C cstar l r W P D G I : ℝ),
    T.Cartesian → 0<u → 2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → 0 ≤ L → 0 ≤ C → l ≤ r →
    (∀ v ∈ A,B<T.vertexValue v) → (∀ v ∈ Outer,T.IsGood v B Λ η) →
    (∀ v ∈ A,(Real.log Silver.rho/8)*T.effectiveWeight B v ≤ visibleExposureMass T Outer A u B Λ η L l r v) →
    (∑ v ∈ A,T.effectiveWeight B v) ≤ P*W*u →
    (∑ v ∈ A,T.effectiveWeight B v*(drawdown (T.descend v).schedule/T.vertexValue (followingExterior v))) ≤ D*W →
    (∑ v ∈ Outer,T.effectiveWeight B v*|T.effectiveGain v Λ|) ≤ G*W →
    (∫ y in l..r,Real.exp (Silver.nu*y)*adjacentPositiveScore
      (VisibleTilePair T Outer A u B Λ η L y) (pairScore T u Λ C cstar) (cutBlocks T (B+Real.exp y))) ≤ I*W →
    (Real.log Silver.rho/8)*(∑ v ∈ A,T.effectiveWeight B v*max (completeScore T v (tileDepth u) Λ cstar) 0) ≤
      (I+8*shadowMass Silver.nu (Real.log Silver.rho/4) (Real.log Silver.rho/2)*D+
        shadowMass Silver.nu (Real.log Silver.rho/4) (Real.log Silver.rho/2)*C*P+
        9*C*shadowMass Silver.nu (-L) L*G)*W := by
  obtain ⟨δ,hδ,hgain⟩ := fallback_gain_budget
  refine ⟨δ,hδ,?_⟩
  intro T Outer A u B Λ η L C cstar l r W P D G I hT hu hB hΛ hη hηδ hL hC hlr
    hA hOuter hExposure hWeight hDebt hGain hIntegral
  let C0 := shadowMass Silver.nu (Real.log Silver.rho/4) (Real.log Silver.rho/2)
  let C1 := shadowMass Silver.nu (-L) L
  have hC0 : 0 ≤ C0 := shadowMass_nonneg _ _ _ Silver.nu_positive (by linarith [Silver.log_rho_positive])
  have hC1 : 0 ≤ C1 := shadowMass_nonneg _ _ _ Silver.nu_positive (by linarith)
  have hLower := exposure_weighted_score_lower T Outer A u B Λ η L cstar l r (Real.log Silver.rho/8) hExposure
  have hCorrection := active_positive_score_integral_bound T Outer A u B Λ η L C cstar l r hB hu hC hlr
  have hD0 := active_start_integral_upper T Outer A u B Λ η L l r
    (fun v => drawdown (T.descend v).schedule/T.vertexValue (followingExterior v)) hlr hA
    (fun v hv => div_nonneg (drawdown_nonneg _) (cartesian_vertex_nonneg T hT _))
  have hD1 := mul_le_mul_of_nonneg_left hDebt hC0
  have hD : (∫ y in l..r,Real.exp (Silver.nu*y)*
      ∑ v ∈ activeStartVertices T (B+Real.exp y) (VisibleTilePair T Outer A u B Λ η L y),
        drawdown (T.descend v).schedule/T.vertexValue (followingExterior v)) ≤ C0*D*W := by
    nlinarith only [hD0,hD1]
  have hN0 := active_start_integral_upper T Outer A u B Λ η L l r (fun _ => 1) hlr hA (fun v hv => by norm_num)
  simp only [mul_one] at hN0
  have hN1 := mul_le_mul_of_nonneg_left hWeight hC0
  have hN : (∫ y in l..r,Real.exp (Silver.nu*y)*
      ∑ v ∈ activeStartVertices T (B+Real.exp y) (VisibleTilePair T Outer A u B Λ η L y),(1:ℝ)) ≤ C0*(P*W*u) := by
    nlinarith only [hN0,hN1]
  have hNC := mul_le_mul_of_nonneg_left hN (div_nonneg hC hu.le)
  have hid : (C/u)*(C0*(P*W*u))=C0*C*P*W := by field_simp <;> ring
  rw [hid] at hNC
  have hG0 := hgain T Outer B Λ η hB hΛ hη hηδ hOuter
  have hG1 := mul_le_mul_of_nonneg_left hGain (by norm_num : (0:ℝ) ≤ 9)
  have hG : (∑ v ∈ shallowCandidates Outer,T.effectiveWeight B v*fallbackGain T Λ v) ≤ 9*G*W := by
    nlinarith only [hG0,hG1]
  have hF0 := successor_shadow_integral_bound T (shallowCandidates Outer) B Λ L l r hL hlr
    (fun v hv => (hOuter v (Finset.mem_filter.mp hv).1).1)
  have hF1 := mul_le_mul_of_nonneg_left hG hC1
  have hF : (∫ y in l..r,Real.exp (Silver.nu*y)*∑ v ∈ shallowCandidates Outer,successorShadow T B Λ L y v) ≤
      9*C1*G*W := by nlinarith only [hF0,hF1]
  have hFC := mul_le_mul_of_nonneg_left hF hC
  have hD8 := mul_le_mul_of_nonneg_left hD (by norm_num : (0:ℝ) ≤ 8)
  change (Real.log Silver.rho/8)*(∑ v ∈ A,T.effectiveWeight B v*max (completeScore T v (tileDepth u) Λ cstar) 0) ≤
    (I+8*C0*D+C0*C*P+9*C*C1*G)*W
  nlinarith only [hLower,hCorrection,hIntegral,hD8,hNC,hFC]

end
end SilverAudit.Tiles
