-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.PruningVertexSets

namespace SilverAudit.Transport
open Bands
noncomputable section
set_option maxHeartbeats 5500000

/-- Literal global-address version of the paper's admissible sets: all
vertices are in U and below v, and every path from v is retained. -/
def RootedAdmissible (T : ScheduleTree) (U : Finset (List Bool)) (v : List Bool)
    (A : Finset (List Bool)) : Prop :=
  A ⊆ U ∧ A ⊆ (T.descend v).vertexPaths.image (fun a => v++a) ∧
    ∀ p q : List Bool,v++(p++q) ∈ A → v++p ∈ A

theorem pruning_image_admissible (T : ScheduleTree) (U : Finset (List Bool)) (v : List Bool)
    (P : RecordPruning (T.descend v)) (ha : PruningAllowed P U v) :
    RootedAdmissible T U v ((pruningVertices P).image (fun a => v++a)) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨a,ha',rfl⟩ := Finset.mem_image.mp hp
    exact (pruningAllowed_iff P U v).mp ha a ha'
  · exact Finset.image_subset_image (pruningVertices_actual P)
  · intro p q hpq
    obtain ⟨a,ha',heq⟩ := Finset.mem_image.mp hpq
    have heq' : a=p++q := List.append_cancel_left heq
    subst a
    exact Finset.mem_image.mpr ⟨p,pruningVertices_closed P p q ha',rfl⟩

theorem rooted_admissible_pruning (T : ScheduleTree) (U : Finset (List Bool)) (v : List Bool)
    (A : Finset (List Bool)) (ha : RootedAdmissible T U v A) :
    ∃ P : RecordPruning (T.descend v),PruningAllowed P U v ∧
      (pruningVertices P).image (fun a => v++a)=A := by
  classical
  let R := (T.descend v).vertexPaths.filter (fun a => v++a ∈ A)
  have hclosed : AncestorClosedSet R := by
    intro p q hpq
    obtain ⟨hactual,hA⟩ := Finset.mem_filter.mp hpq
    exact Finset.mem_filter.mpr ⟨(T.descend v).vertexPaths_prefix p q hactual,ha.2.2 p q hA⟩
  obtain ⟨P,hP⟩ := pruningVertices_surjective (T.descend v) R (Finset.filter_subset _ _) hclosed
  refine ⟨P,?_,?_⟩
  · apply (pruningAllowed_iff P U v).mpr
    intro a hmem
    rw [hP] at hmem
    exact ha.1 (Finset.mem_filter.mp hmem).2
  · rw [hP]
    ext p
    constructor
    · intro hp
      obtain ⟨a,ha',rfl⟩ := Finset.mem_image.mp hp
      exact (Finset.mem_filter.mp ha').2
    · intro hp
      obtain ⟨a,ha',heq⟩ := Finset.mem_image.mp (ha.2.1 hp)
      exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha',by rwa [heq]⟩,heq⟩

theorem pruning_image_score {S : ScheduleTree} (P : RecordPruning S) (reward : List Bool → ℝ)
    (v : List Bool) :
    (∑ p ∈ (pruningVertices P).image (fun a => v++a),reward p)=pruningScore P reward v := by
  classical
  rw [Finset.sum_image (fun a ha b hb heq => List.append_cancel_left heq),pruningScore_sum]

/-- The recursively constructed value is exactly the maximum over all
literal admissible vertex subsets, with a finite attaining subset. -/
theorem actualValue_is_maximum (T : ScheduleTree) (U : Finset (List Bool)) (B Λ penalty : ℝ)
    (v : List Bool) :
    (∀ A : Finset (List Bool),RootedAdmissible T U v A →
      (∑ p ∈ A,(T.splitGain p B Λ-penalty)) ≤ actualValue T U B Λ penalty v) ∧
    ∃ A : Finset (List Bool),RootedAdmissible T U v A ∧
      (∑ p ∈ A,(T.splitGain p B Λ-penalty))=actualValue T U B Λ penalty v := by
  constructor
  · intro A hA
    obtain ⟨P,hallowed,hP⟩ := rooted_admissible_pruning T U v A hA
    rw [← hP,pruning_image_score]
    exact pruningScore_le_bellman P U _ v hallowed
  · obtain ⟨P,hallowed,hscore⟩ := bellmanValue_attained (T.descend v) U
      (fun p => T.splitGain p B Λ-penalty) v
    refine ⟨(pruningVertices P).image (fun a => v++a),pruning_image_admissible T U v P hallowed,?_⟩
    rw [pruning_image_score]
    exact hscore

end
end SilverAudit.Transport
