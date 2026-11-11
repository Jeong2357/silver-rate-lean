-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.SuccessorGapIntegralLemma

namespace SilverAudit.Tiles
open Bands
noncomputable section
set_option maxHeartbeats 7000000

theorem consecutivePairs_mem_iff {α : Type*} (Is : List α) (a b : α) :
    (a,b) ∈ consecutivePairs Is ↔ ∃ front rest : List α,Is=front++a::b::rest := by
  induction Is using List.twoStepInduction with
  | nil =>
    constructor
    · simp only [consecutivePairs,List.not_mem_nil,false_implies]
    · rintro ⟨front,rest,heq⟩
      have hh := congrArg List.length heq
      simp only [List.length_nil,List.length_append,List.length_cons] at hh
      omega
  | singleton I =>
    constructor
    · simp only [consecutivePairs,List.not_mem_nil,false_implies]
    · rintro ⟨front,rest,heq⟩
      have hh := congrArg List.length heq
      simp only [List.length_singleton,List.length_append,List.length_cons,List.length_nil] at hh
      omega
  | cons_cons I J Is ih ihOne =>
    constructor
    · intro hp
      rcases List.mem_cons.mp hp with heq | hp
      · have ha := congrArg Prod.fst heq
        have hb := congrArg Prod.snd heq
        dsimp only at ha hb
        subst a
        subst b
        exact ⟨[],Is,rfl⟩
      · obtain ⟨front,rest,heq⟩ := (ihOne J).mp hp
        exact ⟨I::front,rest,by simpa only [List.cons_append] using congrArg (List.cons I) heq⟩
    · rintro ⟨front,rest,heq⟩
      cases front with
      | nil =>
        have ha := (List.cons.inj heq).1
        have hb := (List.cons.inj (List.cons.inj heq).2).1
        subst I
        subst J
        exact List.mem_cons_self
      | cons K front =>
        have htail := (List.cons.inj heq).2
        exact List.mem_cons_of_mem _ ((ihOne J).mpr ⟨front,rest,htail⟩)

theorem consecutivePairs_map {α β : Type*} (f : α → β) (Is : List α) :
    consecutivePairs (Is.map f)=(consecutivePairs Is).map (fun p => (f p.1,f p.2)) := by
  induction Is using List.twoStepInduction with
  | nil => rfl
  | singleton I => rfl
  | cons_cons I J Is ih ihOne =>
    simpa only [List.map_cons,consecutivePairs] using congrArg (List.cons (f I,f J)) (ihOne J)

theorem consecutivePairs_start_exists {α : Type*} (Is : List α) (v last : α)
    (hlast : Is.getLast?=some last) (hv : v ∈ Is) (hne : v ≠ last) :
    ∃ r : α,(v,r) ∈ consecutivePairs Is := by
  classical
  induction Is using List.twoStepInduction generalizing v last with
  | nil => exact False.elim (List.not_mem_nil hv)
  | singleton I =>
    have hvI : v=I := List.mem_singleton.mp hv
    have hIl : I=last := Option.some.inj hlast
    exact False.elim (hne (hvI.trans hIl))
  | cons_cons I J Is ih ihOne =>
    by_cases hvI : v=I
    · subst v
      exact ⟨J,List.mem_cons_self⟩
    · have htail : v ∈ J::Is := (List.mem_cons.mp hv).resolve_left hvI
      have hlast' : (J::Is).getLast?=some last := by simpa using hlast
      obtain ⟨r,hr⟩ := ihOne J v last hlast' htail hne
      exact ⟨r,List.mem_cons_of_mem _ hr⟩

theorem consecutivePairs_append_last {α : Type*} (Is : List α) (last : α) (p : α × α)
    (hp : p ∈ consecutivePairs (Is++[last])) (hne : p.2 ≠ last) : p ∈ consecutivePairs Is := by
  induction Is using List.twoStepInduction with
  | nil => exact False.elim (List.not_mem_nil hp)
  | singleton I =>
    have heq : p=(I,last) := List.mem_singleton.mp hp
    exact False.elim (hne (congrArg Prod.snd heq))
  | cons_cons I J Is ih ihOne =>
    rcases List.mem_cons.mp hp with heq | hp
    · exact List.mem_cons.mpr (Or.inl heq)
    · exact List.mem_cons_of_mem _ (ihOne J hp)

theorem frontier_neighbor_exists (T : ScheduleTree) (θ : ℝ) (v : List Bool)
    (hv : v ∈ T.frontierPaths θ) (hterm : v.all id=false) :
    ∃ r : List Bool,(v,r) ∈ consecutivePairs (frontierList T θ) ∧ ImmediateFollowing T θ v r := by
  have hvm : v ∈ frontierList T θ := List.mem_toFinset.mp (by rwa [frontierList_toFinset])
  have hne : v ≠ rightmostFrontier T θ := by
    intro heq
    have hh := rightmostFrontier_all T θ
    rw [← heq,hterm] at hh
    cases hh
  obtain ⟨r,hr⟩ := consecutivePairs_start_exists (frontierList T θ) v _ (frontierList_last T θ) hvm hne
  exact ⟨r,hr,(consecutivePairs_mem_iff _ v r).mp hr⟩

theorem frontier_neighbor_blocks (T : ScheduleTree) (θ : ℝ) (v r : List Bool)
    (hp : (v,r) ∈ consecutivePairs (frontierList T θ)) (hr : r.all id=false) :
    ∃ I J : CutBlock,(I,J) ∈ consecutivePairs (cutBlocks T θ) ∧ I.gap=v ∧ J.gap=r := by
  have hne : r ≠ rightmostFrontier T θ := by
    intro heq
    have hh := rightmostFrontier_all T θ
    rw [← heq,hr] at hh
    cases hh
  rw [← cutBlocks_gap_list] at hp
  have hcore := consecutivePairs_append_last ((cutBlocks T θ).map CutBlock.gap) (rightmostFrontier T θ) (v,r) hp hne
  rw [consecutivePairs_map] at hcore
  obtain ⟨p,hp,heq⟩ := List.mem_map.mp hcore
  exact ⟨p.1,p.2,hp,(congrArg Prod.fst heq),(congrArg Prod.snd heq)⟩

end
end SilverAudit.Tiles
