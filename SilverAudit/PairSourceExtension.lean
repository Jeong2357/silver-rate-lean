-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CompleteSourceExtension

namespace SilverAudit.Tiles
open Trajectory Bands SignedIntervals Glue
noncomputable section
set_option maxHeartbeats 6000000

def fallbackPenalty (T : ScheduleTree) (r : List Bool) (u Λ C : ℝ) : ℝ :=
  C/u+C*(|T.effectiveGain r Λ|+|T.effectiveGain (r++[false]) Λ|+|T.effectiveGain (r++[true]) Λ|)

/-- The uniform local shallow conclusion, used as a proved construction
interface when assembling finitely many disjoint chronological pairs. -/
def ShallowExtension (T : ScheduleTree) (r : List Bool) (h u Λ C : ℝ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (j n : ℕ) (rest : Fin j → ArcBlock) (D : Data E n),D.x 0 ≠ 0 →
    (∀ i,0 ≤ inner ℝ (D.x 0) (D.z i)) → (∀ i,0 ≤ inner ℝ (D.x 0) (D.g i)) →
    ∃ m : ℕ,∃ R : Data (Shallow.Extended (Glue.Space (j+2) E)) m,
      List.ofFn R.steps=(T.descend r).schedule++[h]++blockPrefix rest (Fin.last j)++List.ofFn D.steps ∧
      R.x 0 ≠ 0 ∧ SourceBounds R (tileSourceHeight T r) ∧
      ((D.d (Fin.last n)+‖D.g (Fin.last n)‖^2/2)/‖D.x 0‖^2)*
        (∏ i : Fin j,((rest i).b-1)/(rest i).D)^2*
        ((h-2)/ArcCost.phi (prefixMax (T.descend r).schedule))^2*
        Real.exp (-fallbackPenalty T r u Λ C) ≤
        (R.d (Fin.last m)+‖R.g (Fin.last m)‖^2/2)/‖R.x 0‖^2

theorem pair_cost_composition (a e r P fr fv score penalty : ℝ)
    (hP : 0 ≤ P) (hfr : 0 ≤ fr) (hfv : 0 ≤ fv) (ha : a ≤ 2*e)
    (hshallow : e*P*fr*Real.exp (-penalty) ≤ r) :
    a*P*fr*fv*Real.exp (score-penalty) ≤ (2*r)*fv*Real.exp score := by
  have hbase : a*P*fr*Real.exp (-penalty) ≤ 2*r := by
    calc
      _ ≤ (2*e)*P*fr*Real.exp (-penalty) := by gcongr
      _ = 2*(e*P*fr*Real.exp (-penalty)) := by ring
      _ ≤ 2*r := mul_le_mul_of_nonneg_left hshallow (by norm_num)
  calc
    _ = (a*P*fr*Real.exp (-penalty))*(fv*Real.exp score) := by
      rw [sub_eq_add_neg,Real.exp_add]
      ring
    _ ≤ (2*r)*(fv*Real.exp score) :=
      mul_le_mul_of_nonneg_right hbase (mul_nonneg hfv (Real.exp_pos _).le)
    _ = _ := by ring

/-- One actual complete tile followed by its actual shallow neighbor,
every intervening prescribed arc and any positive-source suffix. All
source and cost conditions are retained for reverse chronological reuse. -/
theorem pair_source_extension {T : ScheduleTree} {v r p : List Bool} {h u Λ C cstar : ℝ}
    (hc : CompleteResult T v r p u Λ cstar) (hs : ShallowExtension T r h u Λ C)
    (hp : 2<T.vertexValue p) {j : ℕ} (rest : Fin j → ArcBlock)
    {tail : List ℝ} {a : ℝ} (hw : PositiveWitness tail a) :
    PositiveWitness (((T.descend v).schedule++[T.vertexValue p])++
        ((T.descend r).schedule++[h]++blockPrefix rest (Fin.last j)++tail))
      (a*(∏ i : Fin j,((rest i).b-1)/(rest i).D)^2*
        ((h-2)/ArcCost.phi (prefixMax (T.descend r).schedule))^2*
        ((T.vertexValue p-2)/ArcCost.phi (prefixMax (T.descend v).schedule))^2*
        Real.exp (completeScore T v (tileDepth u) Λ cstar-
          8*drawdown (T.descend v).schedule/T.vertexValue p-fallbackPenalty T r u Λ C)) := by
  obtain ⟨dim,n,D,hsteps,hD,hz,hg,ha⟩ := hw
  obtain ⟨m,R,hRsteps,hR,hbounds,hshallow⟩ := hs (Problem.Space dim) j n rest D hD hz hg
  have hcomplete := complete_source_extension hc hp R hR hbounds
  have hcost := pair_cost_composition a
    ((D.d (Fin.last n)+‖D.g (Fin.last n)‖^2/2)/‖D.x 0‖^2)
    ((R.d (Fin.last m)+‖R.g (Fin.last m)‖^2/2)/‖R.x 0‖^2)
    ((∏ i : Fin j,((rest i).b-1)/(rest i).D)^2)
    (((h-2)/ArcCost.phi (prefixMax (T.descend r).schedule))^2)
    (((T.vertexValue p-2)/ArcCost.phi (prefixMax (T.descend v).schedule))^2)
    (completeScore T v (tileDepth u) Λ cstar-8*drawdown (T.descend v).schedule/T.vertexValue p)
    (fallbackPenalty T r u Λ C) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
    (by convert ha using 1 <;> ring) hshallow
  have hw' := hcomplete.mono (by convert hcost using 1 <;> ring)
  simpa only [hRsteps,hsteps] using hw'

end
end SilverAudit.Tiles
