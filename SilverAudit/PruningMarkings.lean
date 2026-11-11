-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.WeightedPruningBellman

namespace SilverAudit.Transport
open Bands Capacity
noncomputable section
set_option maxHeartbeats 5200000

theorem signed_marking_representation (xs : List (ℝ × Bool)) :
    ∃ mask : Fin (xs.map Prod.fst).length → Bool,signedMarking (xs.map Prod.fst) mask=xs := by
  let mask : Fin (xs.map Prod.fst).length → Bool := fun i =>
    (xs[i.val]'(by simpa only [List.length_map] using i.isLt)).2
  refine ⟨mask,?_⟩
  apply List.ext_getElem
  · simp only [signedMarking,List.length_ofFn,List.length_map]
  · intro i hi hj
    simp only [signedMarking,List.getElem_ofFn,List.getElem_map]
    rfl

theorem signedGapMinimum_le_marked (xs : List (ℝ × Bool)) (Λ : ℝ) (he : MarkedEligible xs) :
    signedGapMinimum (xs.map Prod.fst) Λ ≤ markedCutCost xs [] Λ := by
  classical
  obtain ⟨mask,hmask⟩ := signed_marking_representation xs
  have heligible : Eligible (xs.map Prod.fst).length (fun i => (xs.map Prod.fst)[i.val]) mask := by
    intro i hi
    have hm : ((xs.map Prod.fst)[i.val],mask i) ∈ signedMarking (xs.map Prod.fst) mask :=
      List.mem_ofFn.mpr ⟨i,rfl⟩
    rw [hi,hmask] at hm
    exact he _ hm rfl
  have hm : mask ∈ signedEligibleMasks (xs.map Prod.fst) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,heligible⟩
  have hh := Finset.inf'_le (fun mark => markedCutCost (signedMarking (xs.map Prod.fst) mark) [] Λ) hm
  change signedGapMinimum (xs.map Prod.fst) Λ ≤ markedCutCost (signedMarking (xs.map Prod.fst) mask) [] Λ at hh
  rwa [hmask] at hh

def pruningMarked {T : ScheduleTree} (P : RecordPruning T) : List (ℝ × Bool) :=
  match P with
  | .stop T => markSteps T.schedule false
  | .split q L R => pruningMarked L++(q,true)::pruningMarked R

def PruningAbove {T : ScheduleTree} (P : RecordPruning T) (B : ℝ) : Prop :=
  match P with
  | .stop _ => True
  | .split q L R => B<q ∧ PruningAbove L B ∧ PruningAbove R B

theorem pruningMarked_raw {T : ScheduleTree} (P : RecordPruning T) : (pruningMarked P).map Prod.fst=T.schedule := by
  induction P with
  | stop T => simp [pruningMarked,markSteps,List.map_map,Function.comp_def]
  | split q L R ihL ihR => simp only [pruningMarked,List.map_append,List.map_cons,ihL,ihR,ScheduleTree.schedule]

theorem pruningAbove_of_allowed {T : ScheduleTree} (P : RecordPruning T) (U : Finset (List Bool)) (path : List Bool) (B : ℝ)
    (ha : PruningAllowed P U path) (hb : MarkedAbove T (fun p => decide (p ∈ U)) path B) : PruningAbove P B := by
  induction P generalizing path with
  | stop T => trivial
  | @split left right q L R ihL ihR =>
    refine ⟨?_,ihL _ ha.2.1 hb.left,ihR _ ha.2.2 hb.right⟩
    exact hb [] (ScheduleTree.root_mem _ _ _) (by simpa using ha.1)

theorem pruningMarked_eligible {T : ScheduleTree} (P : RecordPruning T) (B : ℝ) (hB : 2 ≤ B)
    (hp : PruningAbove P B) : MarkedEligible (pruningMarked P) := by
  induction P with
  | stop T => exact markedEligible_unselected _
  | split q L R ihL ihR =>
    exact (ihL hp.2.1).append (MarkedEligible.cons (hB.trans_lt hp.1) (ihR hp.2.2))

theorem signedGapMinimum_le_pruning {T : ScheduleTree} (P : RecordPruning T) (B Λ : ℝ) (hB : 2 ≤ B)
    (hp : PruningAbove P B) : signedGapMinimum T.schedule Λ ≤ markedCutCost (pruningMarked P) [] Λ := by
  have hh := signedGapMinimum_le_marked (pruningMarked P) Λ (pruningMarked_eligible P B hB hp)
  rwa [pruningMarked_raw] at hh

end
end SilverAudit.Transport
