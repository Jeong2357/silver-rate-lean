-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GraphDistanceWalks

namespace SilverAudit.Transport
open Bands Tiles SimpleGraph
open scoped Classical
noncomputable section
set_option maxHeartbeats 9000000

/-- Source maskdiff for actual good band paths with at most d+2 edges.
The factor four is uniform in depth, radius, band and epsilon. -/
theorem actual_mask_variation : ∃ δ : ℝ,0<δ ∧ ∀ (T : ScheduleTree) (A : Finset (List Bool))
    (B Λ η l r L u κ0 κ1 ell ε : ℝ),
    2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → Real.log Silver.rho<ell → 0 ≤ ε → ε ≤ 1/4 →
    1 ≤ collarCount κ0 κ1 ell u →
    let V := T.effectiveOpenBand B l r
    let s := ε/(ell*((tileDepth u:ℝ)+4))
    let H := logisticTransportMask T A B Λ η l r L u κ0 κ1 ell s
    let rem := Real.exp (-s*((collarCount κ0 κ1 ell u:ℝ)*ell/2-ell))
    ∀ v b : V,∀ p : (bandForestGraph V).Walk v b,p.length ≤ tileDepth u+2 →
      (∀ d ∈ p.darts,T.IsGood d.fst.val B Λ η ∧ T.IsGood d.snd.val B Λ η) →
      |H v.val-H b.val| ≤ 4*ε*H b.val+4*rem := by
  obtain ⟨δ,hδ,hupper⟩ := good_forest_edge_upper
  refine ⟨δ,hδ,?_⟩
  intro T A B Λ η l r L u κ0 κ1 ell ε hB hΛ hη hηδ hell hε hε1 hJ
  dsimp only
  let V := T.effectiveOpenBand B l r
  let Bad := transportExcluded T A B Λ η l r L
  let G := bandForestGraph V
  let z : V → ℝ := fun v => Real.log (T.vertexValue v.val-B)
  let distance := bandDistance T V Bad B
  let d := tileDepth u
  let n := 2*(d+2)
  let s := ε/(ell*((d:ℝ)+4))
  let J := collarCount κ0 κ1 ell u
  let τ0 := κ0*Real.log u
  let mid := (τ0+(τ0+J*ell))/2
  let F := logisticCollarCDF s τ0 ell mid
  let H := logisticTransportMask T A B Λ η l r L u κ0 κ1 ell s
  let rem := Real.exp (-s*((J:ℝ)*ell/2-ell))
  have hell0 : 0<ell := Silver.log_rho_positive.trans hell
  have hdpos : 0<(d:ℝ)+4 := by positivity
  have hs : 0 ≤ s := div_nonneg hε (mul_pos hell0 hdpos).le
  intro v b p hlen hgood
  have hcost : graphWalkCost z p ≤ (2*ell)*p.length := graphWalkCost_length_upper z (2*ell) p
    (fun d hd => hupper T V B Λ η ell hB hΛ hη hηδ hell d.fst d.snd d.adj (hgood d hd).1 (hgood d hd).2)
  have hdist := graphBadDistance_lipschitz_walk G (bandBadVertices V Bad) z
    (band_bad_reachable V Bad (transportExcluded_roots T A B Λ η l r L)) p
  have hvEq : graphBadDistance G (bandBadVertices V Bad) z v=distance v.val :=
    (bandDistance_subtype T V Bad B v).symm
  have hbEq : graphBadDistance G (bandBadVertices V Bad) z b=distance b.val :=
    (bandDistance_subtype T V Bad B b).symm
  rw [hvEq,hbEq] at hdist
  have hlen' : (p.length:ℝ) ≤ (d:ℝ)+2 := by exact_mod_cast hlen
  have hnear : |distance v.val-distance b.val| ≤ (n:ℝ)*ell := by
    have hh := mul_le_mul_of_nonneg_left hlen' (by positivity : 0 ≤ 2*ell)
    have heq : (2*ell)*((d:ℝ)+2)=(n:ℝ)*ell := by dsimp only [n]; push_cast; ring
    exact (hdist.trans hcost).trans (by rwa [heq] at hh)
  have hslope : s*ell*((n:ℝ)+1) ≤ 2*ε := by
    have heq : s*ell=ε/((d:ℝ)+4) := by dsimp only [s]; field_simp <;> ring
    rw [heq,div_mul_eq_mul_div]
    apply (div_le_iff₀ hdpos).mpr
    dsimp only [n]
    push_cast
    nlinarith only [hε]
  have hh := logistic_scalar_mask_variation J n s τ0 ell (distance v.val) (distance b.val) (2*ε)
    hJ hs hell0 (by positivity) (by linarith only [hε1]) hslope hnear
  change |H v.val-H b.val| ≤ 4*ε*H b.val+4*rem
  have hh' : |H v.val-H b.val| ≤ 2*(2*ε)*H b.val+4*rem := hh
  nlinarith only [hh']

end
end SilverAudit.Transport
