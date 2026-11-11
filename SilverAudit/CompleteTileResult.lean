-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CutCompleteGeometry

namespace SilverAudit.Tiles
open Bands SignedIntervals HighInterpolation Trajectory
noncomputable section
set_option maxHeartbeats 5400000

/-- Actual complete finite GD data, positive source interface, literal
phi-normalized source score, and retained suffix final energy. The
canonical finite-plane smooth realization is already proved for Data. -/
def CompleteResult (T : ScheduleTree) (v r p : List Bool) (u Λ cstar : ℝ) : Prop :=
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
      R.d (Fin.last allSteps.length)+‖R.g (Fin.last allSteps.length)‖^2/2=
        D.d (Fin.last n)+‖D.g (Fin.last n)‖^2/2 ∧ PreservesSuffix R D

theorem log_depth_complete_result : ∃ cstar > 0,∀ L C a γ : ℝ,
    0<C → 0 ≤ γ → 2*γ<a → ∃ δ u0 : ℝ,0<δ ∧ 1 ≤ u0 ∧
    ∀ (T : ScheduleTree) (v r p : List Bool) (u B Λ η : ℝ),
      u0 ≤ u → 2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ →
      CompleteGeometry T v r p (tileDepth u) B Λ η L →
      T.vertexValue p ≤ C*u^γ*T.vertexValue v →
      negativeMass (T.descend v).schedule ≤ C*u^(-a+γ)*T.intervalMass v → CompleteResult T v r p u Λ cstar := by
  obtain ⟨cstar,hcstar,hbuild⟩ := log_depth_complete_construction
  refine ⟨cstar,hcstar,?_⟩
  intro L C a γ hC hγ hgap
  obtain ⟨δ,u0,hδ,hu0,hfinite⟩ := hbuild L C a γ hC hγ hgap
  exact ⟨δ,u0,hδ,hu0,fun T v r p u B Λ η hu hB hΛ hη hηδ hg hs hn => hfinite T v r p u B Λ η hu hB hΛ hη hηδ hg hs hn⟩

end
end SilverAudit.Tiles
