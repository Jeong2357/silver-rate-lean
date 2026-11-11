-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.PairSourceExtension

namespace SilverAudit.Tiles
open Trajectory Bands SignedIntervals Glue
noncomputable section
set_option maxHeartbeats 6000000

/-- One literal pair and all ordinary arcs after it, before the next
selected pair. The local construction fields are supplied by the proved
complete and shallow lemmas. -/
structure SourcePair (T : ScheduleTree) (u Λ C cstar : ℝ) where
  v : List Bool
  r : List Bool
  p : List Bool
  h : ℝ
  arcCount : ℕ
  arcs : Fin arcCount → ArcBlock
  complete : CompleteResult T v r p u Λ cstar
  shallow : ShallowExtension T r h u Λ C
  exterior : 2<T.vertexValue p

def SourcePair.steps {T : ScheduleTree} {u Λ C cstar : ℝ} (P : SourcePair T u Λ C cstar) : List ℝ :=
  ((T.descend P.v).schedule++[T.vertexValue P.p])++
    ((T.descend P.r).schedule++[P.h]++blockPrefix P.arcs (Fin.last P.arcCount))

def SourcePair.factor {T : ScheduleTree} {u Λ C cstar : ℝ} (P : SourcePair T u Λ C cstar) : ℝ :=
  (∏ i : Fin P.arcCount,((P.arcs i).b-1)/(P.arcs i).D)^2*
    ((P.h-2)/ArcCost.phi (prefixMax (T.descend P.r).schedule))^2*
    ((T.vertexValue P.p-2)/ArcCost.phi (prefixMax (T.descend P.v).schedule))^2

def SourcePair.score {T : ScheduleTree} {u Λ C cstar : ℝ} (P : SourcePair T u Λ C cstar) : ℝ :=
  completeScore T P.v (tileDepth u) Λ cstar-
    8*drawdown (T.descend P.v).schedule/T.vertexValue P.p-fallbackPenalty T P.r u Λ C

theorem SourcePair.extend {T : ScheduleTree} {u Λ C cstar : ℝ} (P : SourcePair T u Λ C cstar)
    {tail : List ℝ} {a : ℝ} (hw : PositiveWitness tail a) :
    PositiveWitness (P.steps++tail) (a*P.factor*Real.exp P.score) := by
  have hh := pair_source_extension P.complete P.shallow P.exterior P.arcs hw
  simpa only [SourcePair.steps,SourcePair.factor,SourcePair.score,List.append_assoc,mul_assoc] using hh

/-- Reverse chronological construction of every finite family. This
produces one actual GD trajectory, rather than multiplying unrelated
worst-case examples. -/
theorem chronological_pair_chain {T : ScheduleTree} {u Λ C cstar : ℝ}
    (pairs : List (SourcePair T u Λ C cstar)) {tail : List ℝ} {a : ℝ} (hw : PositiveWitness tail a) :
    PositiveWitness (pairs.flatMap SourcePair.steps++tail)
      (a*(pairs.map SourcePair.factor).prod*Real.exp (pairs.map SourcePair.score).sum) := by
  induction pairs with
  | nil => simpa using hw
  | cons P pairs ih =>
    have hh := P.extend ih
    have hid : (a*(pairs.map SourcePair.factor).prod*Real.exp (pairs.map SourcePair.score).sum)*
        P.factor*Real.exp P.score=
        a*(P.factor*(pairs.map SourcePair.factor).prod)*Real.exp (P.score+(pairs.map SourcePair.score).sum) := by
      rw [Real.exp_add]
      ring
    simpa only [List.flatMap_cons,List.map_cons,List.prod_cons,List.sum_cons,List.append_assoc,hid] using hh

end
end SilverAudit.Tiles
