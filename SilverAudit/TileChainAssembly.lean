-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TileScoreGrouping
import SilverAudit.HighSpaceTower
import SilverAudit.TrajectoryReindex

namespace SilverAudit.Tiles
open Bands HighParameters HighInterpolation Trajectory
noncomputable section
set_option maxHeartbeats 5600000

structure TileGroup where
  root : List Bool
  exterior : ℝ

def groupKe (T : ScheduleTree) (g : TileGroup) : ℝ :=
  g.exterior-1-SignedIntervals.drawdown (T.descend g.root).schedule
def groupSchedule (T : ScheduleTree) (g : TileGroup) : List ℝ := (T.descend g.root).schedule++[g.exterior]
def groupCost (T : ScheduleTree) (Λ cstar : ℝ) (g : TileGroup) : ℝ :=
  Real.log (actualPairFactor T g.root Λ (groupKe T g) [false]*actualPairFactor T g.root Λ (groupKe T g) [true])+
    tileScore T g.root Λ cstar
def chainSchedule (T : ScheduleTree) : List TileGroup → List ℝ
  | [] => []
  | g::gs => groupSchedule T g++chainSchedule T gs
def chainHeight (T : ScheduleTree) (H : ℝ) : List TileGroup → ℝ
  | [] => H
  | g::_ => tileSourceHeight T g.root
def chainCost (T : ScheduleTree) (Λ cstar : ℝ) : List TileGroup → ℝ
  | [] => 0
  | g::gs => groupCost T Λ cstar g+chainCost T Λ cstar gs

structure GroupInputs (T : ScheduleTree) (B Λ η ε cneg H : ℝ) (g : TileGroup) : Prop where
  nonterminal : g.root.all id=false
  good : ∀ a : List Bool,a.length ≤ 2 → T.IsGood (g.root++a) B Λ η
  padding : ∀ a : List Bool,a.length ≤ 2 → B/(T.vertexValue (g.root++a)-B) ≤ η
  exterior_positive : 0<groupKe T g
  input_positive : 0<H
  beta : tileBeta T g.root (groupKe T g) H ≤ rq+ε
  negative : SignedIntervals.negativeMass (T.descend g.root).schedule/clockMass T g.root 3 ≤
    cneg*tileBeta T g.root (groupKe T g) H

def ChainInputs (T : ScheduleTree) (B Λ η ε cneg H : ℝ) : List TileGroup → Prop
  | [] => True
  | g::gs => GroupInputs T B Λ η ε cneg (chainHeight T H gs) g ∧ ChainInputs T B Λ η ε cneg H gs

/-- Reverse chronological application of the actual high construction.
Every output remains actual finite-dimensional signed GD data with all
source bounds, unchanged final suffix energy, and the summed norm cost.
The numeric group inputs are stated explicitly for later band estimates. -/
theorem actual_tile_chain : ∃ δ ε cneg cstar : ℝ,
    0<δ ∧ δ ≤ 1/2 ∧ 0<ε ∧ 0<cneg ∧ 0<cstar ∧
    ∀ (T : ScheduleTree) (B Λ η : ℝ),2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ →
    ∀ (gs : List TileGroup) (H : ℝ),ChainInputs T B Λ η ε cneg H gs →
    ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (n : ℕ) (D : Data E n),D.x 0 ≠ 0 → SourceBounds D H →
    let allSteps := chainSchedule T gs++List.ofFn D.steps
    ∃ R : Data (SpaceTower E gs.length) allSteps.length,
      List.ofFn R.steps=allSteps ∧ R.x 0 ≠ 0 ∧ SourceBounds R (chainHeight T H gs) ∧
      chainCost T Λ cstar gs ≤ Real.log (‖D.x 0‖^2/‖R.x 0‖^2) ∧
      R.d (Fin.last allSteps.length)+‖R.g (Fin.last allSteps.length)‖^2/2=
        D.d (Fin.last n)+‖D.g (Fin.last n)‖^2/2 ∧ PreservesSuffix R D := by
  obtain ⟨δ,ε,cneg,cstar,hδ,hδhalf,hε,hcneg,hcstar,hhigh⟩ := actual_high_tile
  refine ⟨δ,ε,cneg,cstar,hδ,hδhalf,hε,hcneg,hcstar,?_⟩
  intro T B Λ η hB hΛ hη hηδ gs
  have hη1 : η<1 := by linarith [hηδ.trans hδhalf]
  induction gs with
  | nil =>
    intro H hinput E _ _ _ n D hD hb
    dsimp only
    change ∃ R : Data E (List.ofFn D.steps).length,List.ofFn R.steps=List.ofFn D.steps ∧
      R.x 0 ≠ 0 ∧ SourceBounds R H ∧ 0 ≤ Real.log (‖D.x 0‖^2/‖R.x 0‖^2) ∧
      R.d (Fin.last (List.ofFn D.steps).length)+‖R.g (Fin.last (List.ofFn D.steps).length)‖^2/2=
        D.d (Fin.last n)+‖D.g (Fin.last n)‖^2/2 ∧ PreservesSuffix R D
    let heq : n=(List.ofFn D.steps).length := List.length_ofFn.symm
    let R := D.castLength heq
    refine ⟨R,D.castLength_steps heq,?_,D.castLength_bounds heq H hb,?_,D.castLength_energy heq,PreservesSuffix.castLength D heq⟩
    · rw [D.castLength_source heq]
      exact hD
    rw [D.castLength_source heq]
    rw [div_self (sq_pos_of_pos (norm_pos_iff.mpr hD)).ne',Real.log_one]
  | cons g gs ih =>
    intro H hinput E _ _ _ n D hD hb
    obtain ⟨Q,hQsteps,hQ,hQbounds,hQscore,hQenergy,hQpreserve⟩ := ih H hinput.2 E n D hD hb
    have hi := hinput.1
    have hhead := hhigh T g.root B Λ η hB hΛ hη hηδ hi.nonterminal hi.good hi.padding
      g.exterior (chainHeight T H gs) hi.exterior_positive hi.input_positive hi.beta hi.negative
      (SpaceTower E gs.length) _ Q hQ hQbounds
    dsimp only at hhead
    rw [hQsteps] at hhead
    rw [← List.append_assoc ((T.descend g.root).schedule++[g.exterior]) (chainSchedule T gs) (List.ofFn D.steps)] at hhead
    obtain ⟨R,hRsteps,hR,hRbounds,hRscore,hRenergy,hRpreserve⟩ := hhead
    dsimp only
    change ∃ R : Data (Extended (SpaceTower E gs.length))
        (((T.descend g.root).schedule++[g.exterior]++chainSchedule T gs)++List.ofFn D.steps).length,
      List.ofFn R.steps=((T.descend g.root).schedule++[g.exterior]++chainSchedule T gs)++List.ofFn D.steps ∧
      R.x 0 ≠ 0 ∧ SourceBounds R (tileSourceHeight T g.root) ∧
      groupCost T Λ cstar g+chainCost T Λ cstar gs ≤ Real.log (‖D.x 0‖^2/‖R.x 0‖^2) ∧
      R.d (Fin.last (((T.descend g.root).schedule++[g.exterior]++chainSchedule T gs)++List.ofFn D.steps).length)+
        ‖R.g (Fin.last (((T.descend g.root).schedule++[g.exterior]++chainSchedule T gs)++List.ofFn D.steps).length)‖^2/2=
        D.d (Fin.last n)+‖D.g (Fin.last n)‖^2/2 ∧ PreservesSuffix R D
    refine ⟨R,hRsteps,hR,hRbounds,?_,hRenergy.trans hQenergy,hRpreserve.trans hQpreserve⟩
    have hX : 0<‖R.x 0‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hR)
    have hY : 0<‖Q.x 0‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hQ)
    have hZ : 0<‖D.x 0‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hD)
    have hcost := tile_log_score T g.root B Λ η (groupKe T g) (‖R.x 0‖^2) (‖Q.x 0‖^2) cstar
      hB hΛ hη1 hi.nonterminal hi.exterior_positive hi.good hX hY hRscore
    have hlog : Real.log (‖D.x 0‖^2/‖R.x 0‖^2)=
        Real.log (‖D.x 0‖^2/‖Q.x 0‖^2)+Real.log (‖Q.x 0‖^2/‖R.x 0‖^2) := by
      rw [Real.log_div hZ.ne' hX.ne',Real.log_div hZ.ne' hY.ne',Real.log_div hY.ne' hX.ne']
      ring
    rw [hlog]
    change groupCost T Λ cstar g+chainCost T Λ cstar gs ≤ _
    exact add_le_add hcost hQscore |>.trans_eq (add_comm _ _)

end
end SilverAudit.Tiles
