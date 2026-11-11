-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.BandCompleteTile
import SilverAudit.SuffixSmoothRealization

namespace SilverAudit.Tiles
open Set Bands SignedIntervals HighInterpolation Trajectory
noncomputable section
set_option maxHeartbeats 5800000

/-- The literal smooth-function conclusion of complete interpolation,
including every original signed query and all retained suffix data. -/
def SmoothCompleteResult (T : ScheduleTree) (v r p : List Bool) (u Λ cstar : ℝ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
  ∀ (n : ℕ) (D : Data E n),D.x 0 ≠ 0 → SourceBounds D (tileSourceHeight T r) →
    let gs := completeGroups T v (tileDepth u) (T.vertexValue p)
    let allSteps := ((T.descend v).schedule++[T.vertexValue p])++List.ofFn D.steps
    ∃ R : Data (SpaceTower E gs.length) allSteps.length,
      List.ofFn R.steps=allSteps ∧ R.x 0 ≠ 0 ∧
      0<chainHeight T (tileSourceHeight T r) gs ∧ SourceBounds R (chainHeight T (tileSourceHeight T r) gs) ∧
      completeScore T v (tileDepth u) Λ cstar-8*drawdown (T.descend v).schedule/T.vertexValue p ≤
        Real.log ((‖D.x 0‖^2/‖R.x 0‖^2)*
          (ArcCost.phi (prefixMax (T.descend v).schedule)/(T.vertexValue p-2))^2) ∧
      let P := Moreau.planeEpigraph R.rows R.rows_nonnegative
      ConvexOn ℝ univ (Moreau.envelope P) ∧
      (∀ x,HasGradientAt (Moreau.envelope P) (Moreau.gradient P x) x) ∧
      (∀ x y,‖Moreau.gradient P x-Moreau.gradient P y‖ ≤ ‖x-y‖) ∧
      Moreau.envelope P 0=0 ∧ (∀ x,0 ≤ Moreau.envelope P x) ∧
      (∀ i : Fin (allSteps.length+1),
        SignedPhase.run ((List.ofFn R.steps).take i.val) (Moreau.gradient P) (R.x 0)=R.x i ∧
        Moreau.gradient P (R.x i)=R.g i ∧ Moreau.envelope P (R.x i)=R.d i+‖R.g i‖^2/2 ∧
        Shallow.SourceInterface R.rows (R.x 0) (chainHeight T (tileSourceHeight T r) gs) (R.z i) (R.g i)) ∧
      ∃ U : E →ₗᵢ[ℝ] SpaceTower E gs.length,
        SignedPhase.run ((T.descend v).schedule++[T.vertexValue p]) (Moreau.gradient P) (R.x 0)=U (D.x 0) ∧
        ∀ i : Fin (n+1),Moreau.gradient P (U (D.x i))=U (D.g i) ∧
          Moreau.envelope P (U (D.x i))=D.d i+‖D.g i‖^2/2 ∧ Moreau.proximal P (U (D.x i))=U (D.z i)

/-- The actual counterexample-band construction yields a convex
1-smooth function with minimum zero, the complete source score, exact
signed GD realization, and every prescribed old value/gradient. -/
theorem CompleteResult.smooth {T : ScheduleTree} {v r p : List Bool} {u Λ cstar : ℝ}
    (h : CompleteResult T v r p u Λ cstar) : SmoothCompleteResult T v r p u Λ cstar := by
  intro E _ _ _ n D hD hb
  obtain ⟨R,hsteps,hR,hH,hbounds,hcost,henergy,hpreserve⟩ := h E n D hD hb
  refine ⟨R,hsteps,hR,hH,hbounds,hcost,?_⟩
  dsimp only
  obtain ⟨hψc,hψv,hψ0,hψn,hconv,hgrad,hlip,hzero,hpos,hqueries⟩ :=
    Shallow.smooth_source_realization R _ hbounds
  exact ⟨hconv,hgrad,hlip,hzero,hpos,hqueries,
    hpreserve.realizes_suffix ((T.descend v).schedule++[T.vertexValue p]) hsteps⟩

end
end SilverAudit.Tiles
