-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CollarAlgebra
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.Order.BigOperators.Group.List

namespace SilverAudit.Transport
open SimpleGraph
noncomputable section
set_option maxHeartbeats 7500000

def graphWalkCost {α : Type*} {G : SimpleGraph α} (z : α → ℝ) {v b : α} (p : G.Walk v b) : ℝ :=
  (p.darts.map (fun d => |z d.fst-z d.snd|)).sum

theorem graphWalkCost_nonneg {α : Type*} {G : SimpleGraph α} (z : α → ℝ) {v b : α} (p : G.Walk v b) :
    0 ≤ graphWalkCost z p := by
  apply List.sum_nonneg
  intro t ht
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ht
  exact abs_nonneg _

theorem graphWalkCost_nil {α : Type*} {G : SimpleGraph α} (z : α → ℝ) (v : α) :
    graphWalkCost z (Walk.nil : G.Walk v v)=0 := rfl

theorem graphWalkCost_cons {α : Type*} {G : SimpleGraph α} (z : α → ℝ) {v t b : α}
    (h : G.Adj v t) (p : G.Walk t b) :
    graphWalkCost z (Walk.cons h p)=|z v-z t|+graphWalkCost z p := rfl

theorem graphWalkCost_append {α : Type*} {G : SimpleGraph α} (z : α → ℝ) {v t b : α}
    (p : G.Walk v t) (q : G.Walk t b) : graphWalkCost z (p.append q)=graphWalkCost z p+graphWalkCost z q := by
  induction p with
  | nil => simp [graphWalkCost_nil]
  | cons h p ih => simp only [Walk.cons_append,graphWalkCost_cons,ih,add_assoc]

theorem graphWalkCost_bypass_le {α : Type*} [DecidableEq α] {G : SimpleGraph α} (z : α → ℝ)
    {v b : α} (p : G.Walk v b) : graphWalkCost z p.bypass ≤ graphWalkCost z p := by
  apply (p.darts_bypass_sublist_darts.map (fun d => |z d.fst-z d.snd|)).sum_le_sum
  intro t ht
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ht
  exact abs_nonneg _

theorem graphWalkCost_altitude {α : Type*} {G : SimpleGraph α} (z : α → ℝ) {v b : α} (p : G.Walk v b) :
    |z v-z b| ≤ graphWalkCost z p := by
  induction p with
  | nil => simp [graphWalkCost_nil]
  | @cons v t b h p ih =>
    rw [graphWalkCost_cons]
    exact (abs_sub_le (z v) (z t) (z b)).trans (add_le_add le_rfl ih)

abbrev BadGraphPath {α : Type*} (G : SimpleGraph α) (Bad : Finset α) (v : α) :=
  Σ b : Bad,G.Path v b.val

def badPathCosts {α : Type*} [Fintype α] (G : SimpleGraph α) (Bad : Finset α) (z : α → ℝ) (v : α) : Finset ℝ := by
  classical
  exact Finset.univ.image (fun p : BadGraphPath G Bad v => graphWalkCost z p.2.val)

def graphBadDistance {α : Type*} [Fintype α] (G : SimpleGraph α) (Bad : Finset α) (z : α → ℝ) (v : α) : ℝ := by
  classical
  exact if h : (badPathCosts G Bad z v).Nonempty then (badPathCosts G Bad z v).min' h else 0

theorem graphBadDistance_nonneg {α : Type*} [Fintype α] (G : SimpleGraph α) (Bad : Finset α) (z : α → ℝ) (v : α) :
    0 ≤ graphBadDistance G Bad z v := by
  classical
  unfold graphBadDistance
  split_ifs with h
  · have hm := Finset.min'_mem (badPathCosts G Bad z v) h
    obtain ⟨p,hp,heq⟩ := Finset.mem_image.mp hm
    rw [← heq]
    exact graphWalkCost_nonneg z p.2.val
  · exact le_rfl

theorem badPathCosts_nonempty {α : Type*} [Fintype α] (G : SimpleGraph α) (Bad : Finset α) (z : α → ℝ) (v : α)
    (hreach : ∃ b ∈ Bad,G.Reachable v b) : (badPathCosts G Bad z v).Nonempty := by
  classical
  obtain ⟨b,hb,⟨p⟩⟩ := hreach
  exact ⟨graphWalkCost z p.bypass,Finset.mem_image.mpr ⟨⟨⟨b,hb⟩,p.toPath⟩,Finset.mem_univ _,rfl⟩⟩

theorem graphBadDistance_attained {α : Type*} [Fintype α] (G : SimpleGraph α) (Bad : Finset α) (z : α → ℝ) (v : α)
    (hreach : ∃ b ∈ Bad,G.Reachable v b) :
    ∃ b ∈ Bad,∃ p : G.Path v b,graphWalkCost z p.val=graphBadDistance G Bad z v := by
  classical
  have hn := badPathCosts_nonempty G Bad z v hreach
  have hm := Finset.min'_mem (badPathCosts G Bad z v) hn
  obtain ⟨p,hp,heq⟩ := Finset.mem_image.mp hm
  refine ⟨p.1.val,p.1.property,p.2,?_⟩
  simpa only [graphBadDistance,dif_pos hn] using heq

theorem graphBadDistance_le_walk {α : Type*} [Fintype α] (G : SimpleGraph α) (Bad : Finset α) (z : α → ℝ)
    {v b : α} (hb : b ∈ Bad) (p : G.Walk v b) : graphBadDistance G Bad z v ≤ graphWalkCost z p := by
  classical
  have hn := badPathCosts_nonempty G Bad z v ⟨b,hb,⟨p⟩⟩
  have hm : graphWalkCost z p.bypass ∈ badPathCosts G Bad z v :=
    Finset.mem_image.mpr ⟨⟨⟨b,hb⟩,p.toPath⟩,Finset.mem_univ _,rfl⟩
  have hh : graphBadDistance G Bad z v ≤ graphWalkCost z p.bypass := by
    simpa only [graphBadDistance,dif_pos hn] using Finset.min'_le _ _ hm
  exact hh.trans (graphWalkCost_bypass_le z p)

theorem graphBadDistance_bad {α : Type*} [Fintype α] (G : SimpleGraph α) (Bad : Finset α) (z : α → ℝ)
    (v : α) (hv : v ∈ Bad) : graphBadDistance G Bad z v=0 := by
  apply le_antisymm _ (graphBadDistance_nonneg G Bad z v)
  exact graphBadDistance_le_walk G Bad z hv Walk.nil

theorem graphBadDistance_adjacent {α : Type*} [Fintype α] (G : SimpleGraph α) (Bad : Finset α) (z : α → ℝ)
    {v t : α} (h : G.Adj v t) (hreach : ∃ b ∈ Bad,G.Reachable t b) :
    graphBadDistance G Bad z v ≤ |z v-z t|+graphBadDistance G Bad z t := by
  obtain ⟨b,hb,p,hcost⟩ := graphBadDistance_attained G Bad z t hreach
  have hh := graphBadDistance_le_walk G Bad z hb (Walk.cons h p.val)
  rwa [graphWalkCost_cons,hcost] at hh

theorem graphBadDistance_lipschitz_edge {α : Type*} [Fintype α] (G : SimpleGraph α) (Bad : Finset α) (z : α → ℝ)
    {v t : α} (h : G.Adj v t) (hv : ∃ b ∈ Bad,G.Reachable v b) (ht : ∃ b ∈ Bad,G.Reachable t b) :
    |graphBadDistance G Bad z v-graphBadDistance G Bad z t| ≤ |z v-z t| := by
  have h1 := graphBadDistance_adjacent G Bad z h ht
  have h2 := graphBadDistance_adjacent G Bad z h.symm hv
  rw [abs_sub_comm (z t) (z v)] at h2
  exact abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩

end
end SilverAudit.Transport
