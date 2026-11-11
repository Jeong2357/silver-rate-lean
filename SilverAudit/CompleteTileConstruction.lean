-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TileChainCost

namespace SilverAudit.Tiles
open Bands SignedIntervals HighInterpolation Trajectory
noncomputable section
set_option maxHeartbeats 5600000

theorem tileSourceHeight_positive (T : ScheduleTree) (v : List Bool) (B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1)
    (hgood : ∀ a : List Bool,a.length ≤ 2 → T.IsGood (v++a) B Λ η) : 0<tileSourceHeight T v :=
  add_pos (clockMass_positive T v 3) (clockPivot_positive T v B Λ η hB hΛ hη hgood 1)

theorem chainHeight_positive (T : ScheduleTree) (B Λ η ε cneg H : ℝ) (gs : List TileGroup)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1) (hH : 0<H)
    (hi : ChainInputs T B Λ η ε cneg H gs) : 0<chainHeight T H gs := by
  cases gs with
  | nil => exact hH
  | cons g gs => exact tileSourceHeight_positive T g.root B Λ η hB hΛ hη hi.1.good

/-- The entire actual complete-tile construction and its literal source
score, conditional only on the explicit per-group beta/negative-mass
inputs. The logarithmic-depth band estimates must still discharge those
inputs before this is the paper's complete-tile lemma. -/
theorem complete_tile_construction : ∃ δ ε cneg cstar : ℝ,
    0<δ ∧ δ ≤ 1/2 ∧ 0<ε ∧ 0<cneg ∧ 0<cstar ∧
    ∀ (T : ScheduleTree) (v : List Bool) (d : ℕ) (h H B Λ η : ℝ),
      2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → v.all id=false → 0<H → 4 ≤ h →
      drawdown (T.descend v).schedule ≤ h/4 →
      (∀ a : List Bool,a.length ≤ d+2 → T.IsGood (v++a) B Λ η) →
      ChainInputs T B Λ η ε cneg H (completeGroups T v d h) →
      ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      ∀ (n : ℕ) (D : Data E n),D.x 0 ≠ 0 → SourceBounds D H →
      let gs := completeGroups T v d h
      let allSteps := ((T.descend v).schedule++[h])++List.ofFn D.steps
      ∃ R : Data (SpaceTower E gs.length) allSteps.length,
        List.ofFn R.steps=allSteps ∧ R.x 0 ≠ 0 ∧
        0<chainHeight T H gs ∧ SourceBounds R (chainHeight T H gs) ∧
        completeScore T v d Λ cstar-8*drawdown (T.descend v).schedule/h ≤
          Real.log ((‖D.x 0‖^2/‖R.x 0‖^2)*
            (ArcCost.phi (prefixMax (T.descend v).schedule)/(h-2))^2) ∧
        R.d (Fin.last allSteps.length)+‖R.g (Fin.last allSteps.length)‖^2/2=
          D.d (Fin.last n)+‖D.g (Fin.last n)‖^2/2 ∧ PreservesSuffix R D := by
  obtain ⟨δ,ε,cneg,cstar,hδ,hδhalf,hε,hcneg,hcstar,hchain⟩ := actual_tile_chain
  refine ⟨δ,ε,cneg,cstar,hδ,hδhalf,hε,hcneg,hcstar,?_⟩
  intro T v d h H B Λ η hB hΛ hη hηδ hv hH hh hdebt hgood hi E _ _ _ n D hD hb
  dsimp only
  have hη1 : η<1 := by linarith [hηδ.trans hδhalf]
  have hpos : ∀ a : List Bool,a.length < d → 0<T.vertexValue (v++a) := by
    intro a ha
    have hg := (hgood a (by omega)).1
    linarith
  have hKe : 0<h-1-drawdown (T.descend v).schedule := by linarith
  have hout := hchain T B Λ η hB hΛ hη hηδ (completeGroups T v d h) H hi E n D hD hb
  dsimp only at hout
  rw [completeGroups_schedule T v d h hpos] at hout
  obtain ⟨R,hsteps,hR,hbounds,hcost,henergy,hpreserve⟩ := hout
  rw [complete_chain_cost T v d h B Λ η cstar hB hΛ hη1 hv hKe hgood] at hcost
  have hheight := chainHeight_positive T B Λ η ε cneg H (completeGroups T v d h) hB hΛ hη1 hH hi
  refine ⟨R,hsteps,hR,hheight,hbounds,?_,henergy,hpreserve⟩
  have hphi : T.intervalMass v ≤ ArcCost.phi (prefixMax (T.descend v).schedule) := by
    have hh := ArcCost.phi_lower _ (prefixMax_nonneg (T.descend v).schedule)
    unfold ScheduleTree.intervalMass
    linarith only [hh]
  exact complete_norm_to_score _ _ h _ _ _ _ (sq_pos_of_pos (norm_pos_iff.mpr hR))
    (sq_pos_of_pos (norm_pos_iff.mpr hD)) hh (drawdown_nonneg _) hdebt
    (Shallow.intervalMass_positive T v) hphi hcost

end
end SilverAudit.Tiles
