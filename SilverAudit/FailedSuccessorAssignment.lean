-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.FailedExposureMass

namespace SilverAudit.Tiles
open Bands MeasureTheory Set
noncomputable section
set_option maxHeartbeats 7500000

structure StartGeometry (T : ScheduleTree) (Outer A : Finset (List Bool)) (u B : ℝ) (v : List Bool) : Prop where
  selected : v ∈ A
  nonterminal : v.all id=false
  descendants : ∀ a : List Bool,a.length ≤ tileDepth u+2 → v++a ∈ Outer
  frontier : ∀ y ∈ sourceWindow T B v,v ∈ T.frontierPaths (B+Real.exp y)

/-- Every failed start has an actual bad successor interval. If the
successor satisfies the shallow conditions, both nonterminal blocks are
present in the literal cut list and give a visible selected pair. -/
theorem failed_visible_successor (T : ScheduleTree) (Outer A : Finset (List Bool))
    (u B Λ η L y : ℝ) (v : List Bool) (hv : StartGeometry T Outer A u B v)
    (hNT : ∀ r ∈ Outer,r.all id=false) (hy : y ∈ failedVisibleSet T Outer A u B Λ η L v) :
    ∃ r : List Bool,(v,r) ∈ consecutivePairs (frontierList T (B+Real.exp y)) ∧
      r ∈ badSuccessorGaps T Outer B η L y := by
  classical
  obtain ⟨r,hpair,hi⟩ := frontier_neighbor_exists T (B+Real.exp y) v (hv.frontier y hy.1) hv.nonterminal
  refine ⟨r,hpair,Finset.mem_filter.mpr ⟨(immediate_frontier_mem T _ v r hi).2,?_⟩⟩
  intro hs
  obtain ⟨hr,hL,hR⟩ := Finset.mem_filter.mp hs.1
  obtain ⟨I,J,hIJ,hI,hJ⟩ := frontier_neighbor_blocks T _ v r hpair (hNT r hr)
  have hvis : VisibleTilePair T Outer A u B Λ η L y I J := {
    selected := by rw [hI]; exact hv.selected
    descendants := by rw [hI]; exact hv.descendants
    neighbor := by rw [hJ]; exact hr
    neighbor_left := by rw [hJ]; exact hL
    neighbor_right := by rw [hJ]; exact hR
    noncancelling := by rw [hJ]; exact hs.2.1
    chronological := by rw [hI,hJ]; exact hi
    visible := by rw [hJ]; exact hs.2.2
    window := by rw [hI]; exact hy.1
  }
  have hp : (I,J) ∈ activeCutPairs T (B+Real.exp y) (VisibleTilePair T Outer A u B Λ η L y) :=
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hIJ,hvis⟩
  have hstart : v ∈ activeStartVertices T (B+Real.exp y) (VisibleTilePair T Outer A u B Λ η L y) :=
    Finset.mem_image.mpr ⟨(I,J),hp,hI⟩
  exact hy.2 hstart

/-- At every cut the successor assignment is injective, so the number of
failed source windows is at most the literal number of bad gap intervals. -/
theorem failed_successor_count_bound (T : ScheduleTree) (Outer A V : Finset (List Bool))
    (u B Λ η L y : ℝ) (hV : ∀ v ∈ V,StartGeometry T Outer A u B v)
    (hNT : ∀ r ∈ Outer,r.all id=false) :
    (∑ v ∈ V,(failedVisibleSet T Outer A u B Λ η L v).indicator (fun _ => (1:ℝ)) y) ≤
      (badSuccessorGaps T Outer B η L y).card := by
  classical
  let F := V.filter (fun v => y ∈ failedVisibleSet T Outer A u B Λ η L v)
  let Bad := badSuccessorGaps T Outer B η L y
  have hex : ∀ v : F,∃ r : List Bool,(v.val,r) ∈ consecutivePairs (frontierList T (B+Real.exp y)) ∧ r ∈ Bad := by
    intro v
    obtain ⟨hvV,hfail⟩ := Finset.mem_filter.mp v.property
    exact failed_visible_successor T Outer A u B Λ η L y v.val (hV v.val hvV) hNT hfail
  choose successor hsuccessor using hex
  let f : F → Bad := fun v => ⟨successor v,(hsuccessor v).2⟩
  have hinj : Function.Injective f := by
    intro v z heq
    have hs : successor v=successor z := congrArg Subtype.val heq
    have hp := List.inj_on_of_nodup_map
      (consecutivePairs_right_nodup id (frontierList T (B+Real.exp y)) (by simpa using frontierList_nodup T (B+Real.exp y)))
      (hsuccessor v).1 (hsuccessor z).1 hs
    exact Subtype.ext (congrArg Prod.fst hp)
  have hc : F.card ≤ Bad.card := by simpa using Fintype.card_le_of_injective f hinj
  have heq : (∑ v ∈ V,(failedVisibleSet T Outer A u B Λ η L v).indicator (fun _ => (1:ℝ)) y)=(F.card : ℝ) := by
    dsimp only [F]
    rw [card_filter_real]
    apply Finset.sum_congr rfl
    intro v hv
    simp only [Set.indicator]
  rw [heq]
  exact_mod_cast hc

end
end SilverAudit.Tiles
