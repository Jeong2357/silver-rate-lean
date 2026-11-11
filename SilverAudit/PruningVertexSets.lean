-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ActualForestPruning

namespace SilverAudit.Transport
open Bands
noncomputable section
set_option maxHeartbeats 5500000

def pruningVertices {T : ScheduleTree} (P : RecordPruning T) : Finset (List Bool) :=
  match P with
  | .stop _ => ∅
  | .split _ L R => insert [] ((pruningVertices L).image (fun a => false::a) ∪
      (pruningVertices R).image (fun a => true::a))

def AncestorClosedSet (A : Finset (List Bool)) : Prop :=
  ∀ p q : List Bool,p++q ∈ A → p ∈ A

theorem pruningVertices_left {left right : ScheduleTree} (q : ℝ)
    (L : RecordPruning left) (R : RecordPruning right) (a : List Bool) :
    false::a ∈ pruningVertices (.split q L R) ↔ a ∈ pruningVertices L := by
  classical
  simp [pruningVertices]

theorem pruningVertices_right {left right : ScheduleTree} (q : ℝ)
    (L : RecordPruning left) (R : RecordPruning right) (a : List Bool) :
    true::a ∈ pruningVertices (.split q L R) ↔ a ∈ pruningVertices R := by
  classical
  simp [pruningVertices]

theorem pruningVertices_actual {T : ScheduleTree} (P : RecordPruning T) :
    pruningVertices P ⊆ T.vertexPaths := by
  induction P with
  | stop T => exact Finset.empty_subset _
  | @split left right q L R ihL ihR =>
    intro a ha
    cases a with
    | nil => exact ScheduleTree.root_mem _ _ _
    | cons b a =>
      cases b
      · exact (ScheduleTree.left_path_mem left right q a).mpr (ihL ((pruningVertices_left q L R a).mp ha))
      · exact (ScheduleTree.right_path_mem left right q a).mpr (ihR ((pruningVertices_right q L R a).mp ha))

theorem pruningVertices_closed {T : ScheduleTree} (P : RecordPruning T) :
    AncestorClosedSet (pruningVertices P) := by
  induction P with
  | stop T => intro p q h; exact False.elim (Finset.notMem_empty _ h)
  | @split left right v L R ihL ihR =>
    intro p q hpq
    cases p with
    | nil => exact Finset.mem_insert_self _ _
    | cons b p =>
      cases b
      · exact (pruningVertices_left v L R p).mpr (ihL p q ((pruningVertices_left v L R (p++q)).mp hpq))
      · exact (pruningVertices_right v L R p).mpr (ihR p q ((pruningVertices_right v L R (p++q)).mp hpq))

theorem pruningScore_sum {T : ScheduleTree} (P : RecordPruning T) (reward : List Bool → ℝ) (path : List Bool) :
    pruningScore P reward path=∑ a ∈ pruningVertices P,reward (path++a) := by
  classical
  induction P generalizing path with
  | stop T => simp only [pruningScore,pruningVertices,Finset.sum_empty]
  | @split left right q L R ihL ihR =>
    have hnil : [] ∉ (pruningVertices L).image (fun a => false::a) ∪
        (pruningVertices R).image (fun a => true::a) := by simp
    rw [pruningScore,pruningVertices,Finset.sum_insert hnil,
      Finset.sum_union (cons_false_true_images_disjoint _ _),
      Finset.sum_image (fun a ha b hb heq => (List.cons.inj heq).2),
      Finset.sum_image (fun a ha b hb heq => (List.cons.inj heq).2),ihL,ihR]
    simp only [List.append_assoc,List.singleton_append,List.append_nil]
    ring

theorem pruningAllowed_iff {T : ScheduleTree} (P : RecordPruning T) (U : Finset (List Bool)) (path : List Bool) :
    PruningAllowed P U path ↔ ∀ a ∈ pruningVertices P,path++a ∈ U := by
  classical
  induction P generalizing path with
  | stop T => simp [PruningAllowed,pruningVertices]
  | @split left right q L R ihL ihR =>
    rw [PruningAllowed,ihL,ihR]
    constructor
    · rintro ⟨hp,hl,hr⟩ a ha
      cases a with
      | nil => simpa only [List.append_nil] using hp
      | cons b a =>
        cases b
        · simpa only [List.append_assoc,List.singleton_append] using hl a ((pruningVertices_left q L R a).mp ha)
        · simpa only [List.append_assoc,List.singleton_append] using hr a ((pruningVertices_right q L R a).mp ha)
    · intro h
      refine ⟨?_,?_,?_⟩
      · simpa only [List.append_nil] using h [] (Finset.mem_insert_self _ _)
      · intro a ha
        simpa only [List.append_assoc,List.singleton_append] using h (false::a) ((pruningVertices_left q L R a).mpr ha)
      · intro a ha
        simpa only [List.append_assoc,List.singleton_append] using h (true::a) ((pruningVertices_right q L R a).mpr ha)

/-- Every literal finite ancestor-closed set is represented, including the
empty set. Thus the optimization ranges over exactly the paper's sets. -/
theorem pruningVertices_surjective (T : ScheduleTree) (A : Finset (List Bool))
    (hactual : A ⊆ T.vertexPaths) (hclosed : AncestorClosedSet A) :
    ∃ P : RecordPruning T,pruningVertices P=A := by
  classical
  induction T generalizing A with
  | leaf xs =>
    have hA : A=∅ := Finset.subset_empty.mp hactual
    exact ⟨.stop _,hA.symm⟩
  | node left q right ihL ihR =>
    by_cases hroot : [] ∈ A
    · let AL := left.vertexPaths.filter (fun a => false::a ∈ A)
      let AR := right.vertexPaths.filter (fun a => true::a ∈ A)
      have hLc : AncestorClosedSet AL := by
        intro p s hps
        have hAps : false::(p++s) ∈ A := (Finset.mem_filter.mp hps).2
        have hAp : false::p ∈ A := hclosed (false::p) s hAps
        exact Finset.mem_filter.mpr ⟨(ScheduleTree.left_path_mem left right q p).mp (hactual hAp),hAp⟩
      have hRc : AncestorClosedSet AR := by
        intro p s hps
        have hAps : true::(p++s) ∈ A := (Finset.mem_filter.mp hps).2
        have hAp : true::p ∈ A := hclosed (true::p) s hAps
        exact Finset.mem_filter.mpr ⟨(ScheduleTree.right_path_mem left right q p).mp (hactual hAp),hAp⟩
      obtain ⟨L,hL⟩ := ihL AL (Finset.filter_subset _ _) hLc
      obtain ⟨R,hR⟩ := ihR AR (Finset.filter_subset _ _) hRc
      refine ⟨.split q L R,?_⟩
      ext a
      cases a with
      | nil => simp [pruningVertices,hroot]
      | cons b a =>
        cases b
        · rw [pruningVertices_left,hL]
          simp only [AL,Finset.mem_filter]
          exact and_iff_right_of_imp (fun ha => (ScheduleTree.left_path_mem left right q a).mp (hactual ha))
        · rw [pruningVertices_right,hR]
          simp only [AR,Finset.mem_filter]
          exact and_iff_right_of_imp (fun ha => (ScheduleTree.right_path_mem left right q a).mp (hactual ha))
    · have hA : A=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro a ha
        exact hroot (hclosed [] a ha)
      exact ⟨.stop _,hA.symm⟩

end
end SilverAudit.Transport
