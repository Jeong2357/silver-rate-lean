-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ShortestBadRoutes

namespace SilverAudit.Transport
open SimpleGraph
noncomputable section
set_option maxHeartbeats 7500000

variable {α : Type*} [Fintype α] [DecidableEq α]

def graphClosedNeighbors (G : SimpleGraph α) (v : α) : Finset α := by
  classical
  exact insert v (Finset.univ.filter (fun w => G.Adj v w))

def graphHopBall (G : SimpleGraph α) : ℕ → α → Finset α
  | 0,b => {b}
  | n+1,b => (graphHopBall G n b).biUnion (graphClosedNeighbors G)

theorem graphHopBall_step (G : SimpleGraph α) (n : ℕ) (b : α) :
    graphHopBall G n b ⊆ graphHopBall G (n+1) b := by
  intro v hv
  exact Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_insert_self _ _⟩

theorem graphHopBall_mono (G : SimpleGraph α) (b : α) : Monotone (fun n => graphHopBall G n b) :=
  monotone_nat_of_le_succ (fun n => graphHopBall_step G n b)

theorem graph_walk_mem_hopBall (G : SimpleGraph α) {v b : α} (p : G.Walk v b) :
    v ∈ graphHopBall G p.length b := by
  classical
  induction p with
  | nil => exact Finset.mem_singleton_self _
  | @cons v t b h p ih =>
    exact Finset.mem_biUnion.mpr ⟨t,ih,Finset.mem_insert.mpr (Or.inr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.symm⟩))⟩

theorem graphHopBall_card (G : SimpleGraph α) [DecidableRel G.Adj] (K : ℕ)
    (hdegree : ∀ v : α,(Finset.univ.filter (fun w => G.Adj v w)).card ≤ K) (n : ℕ) (b : α) :
    (graphHopBall G n b).card ≤ (K+1)^n := by
  induction n with
  | zero => simp [graphHopBall]
  | succ n ih =>
    have hc : ∀ v : α,(graphClosedNeighbors G v).card ≤ K+1 := by
      intro v
      have heq : graphClosedNeighbors G v=insert v (Finset.univ.filter (fun w => G.Adj v w)) := by
        ext w
        simp [graphClosedNeighbors]
      rw [heq]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hdegree v) 1)
    calc
      _ ≤ ∑ v ∈ graphHopBall G n b,(graphClosedNeighbors G v).card := Finset.card_biUnion_le
      _ ≤ ∑ v ∈ graphHopBall G n b,(K+1) := Finset.sum_le_sum (fun v hv => hc v)
      _ = (graphHopBall G n b).card*(K+1) := by simp
      _ ≤ (K+1)^n*(K+1) := Nat.mul_le_mul_right _ ih
      _ = (K+1)^(n+1) := (pow_succ _ _).symm

theorem near_bad_hopBall (G : SimpleGraph α) (Bad : Finset α) (z : α → ℝ) (ell τ : ℝ)
    (hell : 0<ell)
    (hgood : ∀ v t : α,G.Adj v t → v ∉ Bad → t ∉ Bad → ell ≤ |z v-z t|)
    (v : α) (hreach : ∃ b ∈ Bad,G.Reachable v b) (hv : graphBadDistance G Bad z v ≤ τ) :
    ∃ b ∈ Bad,v ∈ graphHopBall G ⌈1+τ/ell⌉₊ b ∧ |z v-z b| ≤ τ := by
  obtain ⟨b,hb,p,hcost,hclean⟩ := graphBadDistance_clean_attained G Bad z v hreach
  have hhop := clean_route_hop_bound Bad z ell hell.le hgood p hclean
  have hlen : (p.length : ℝ) ≤ 1+τ/ell := by
    have hh : ell*((p.length : ℝ)-1) ≤ τ := hhop.trans (hcost.le.trans hv)
    have hh' := (le_div_iff₀ hell).mpr (show ((p.length : ℝ)-1)*ell ≤ τ by nlinarith only [hh])
    linarith only [hh']
  have hn : p.length ≤ ⌈1+τ/ell⌉₊ := by
    exact_mod_cast hlen.trans (Nat.le_ceil _)
  refine ⟨b,hb,graphHopBall_mono G b hn (graph_walk_mem_hopBall G p),?_⟩
  exact (graphWalkCost_altitude z p).trans (hcost.le.trans hv)

end
end SilverAudit.Transport
