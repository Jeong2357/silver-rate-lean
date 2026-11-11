-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.BandForestGraph

namespace SilverAudit.Transport
open SimpleGraph
noncomputable section
set_option maxHeartbeats 7500000

/-- Stop at the first excluded vertex. This gives a literal route with
no excluded interior vertex and cannot increase its weighted length. -/
theorem graph_walk_stop_at_bad {α : Type*} {G : SimpleGraph α} (Bad : Finset α) (z : α → ℝ)
    {v b : α} (p : G.Walk v b) (hb : b ∈ Bad) :
    ∃ c ∈ Bad,∃ q : G.Walk v c,graphWalkCost z q ≤ graphWalkCost z p ∧
      ∀ d ∈ q.darts,d.fst ∉ Bad := by
  classical
  induction p with
  | @nil t => exact ⟨t,hb,Walk.nil,le_rfl,by simp⟩
  | @cons v t b h p ih =>
    by_cases hv : v ∈ Bad
    · exact ⟨v,hv,Walk.nil,graphWalkCost_nonneg z (Walk.cons h p),by simp⟩
    · obtain ⟨c,hc,q,hcost,hclean⟩ := ih hb
      refine ⟨c,hc,Walk.cons h q,?_,?_⟩
      · rw [graphWalkCost_cons,graphWalkCost_cons]
        exact add_le_add le_rfl hcost
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hv
        · exact hclean d hd

theorem graphBadDistance_clean_attained {α : Type*} [Fintype α] (G : SimpleGraph α) (Bad : Finset α)
    (z : α → ℝ) (v : α) (hreach : ∃ b ∈ Bad,G.Reachable v b) :
    ∃ b ∈ Bad,∃ p : G.Walk v b,graphWalkCost z p=graphBadDistance G Bad z v ∧
      ∀ d ∈ p.darts,d.fst ∉ Bad := by
  obtain ⟨b,hb,p,hcost⟩ := graphBadDistance_attained G Bad z v hreach
  obtain ⟨c,hc,q,hq,hclean⟩ := graph_walk_stop_at_bad Bad z p.val hb
  refine ⟨c,hc,q,le_antisymm (hq.trans hcost.le) (graphBadDistance_le_walk G Bad z hc q),hclean⟩

/-- All edges before the final excluded endpoint have two good endpoints.
A lower good-edge length therefore controls the literal number of hops. -/
theorem clean_route_hop_bound {α : Type*} {G : SimpleGraph α} (Bad : Finset α) (z : α → ℝ) (ell : ℝ)
    (hell : 0 ≤ ell)
    (hgood : ∀ v t : α,G.Adj v t → v ∉ Bad → t ∉ Bad → ell ≤ |z v-z t|)
    {v b : α} (p : G.Walk v b) (hclean : ∀ d ∈ p.darts,d.fst ∉ Bad) :
    ell*((p.length : ℝ)-1) ≤ graphWalkCost z p := by
  induction p with
  | nil => simpa only [Walk.length_nil,Nat.cast_zero,zero_sub,mul_neg,mul_one,graphWalkCost_nil] using neg_nonpos.mpr hell
  | @cons v t b h p ih =>
    have htail : ∀ d ∈ p.darts,d.fst ∉ Bad := fun d hd => hclean d (List.mem_cons_of_mem _ hd)
    have hi := ih htail
    cases p with
    | nil =>
      simp only [Walk.length_cons,Walk.length_nil,Nat.cast_zero,zero_add,Nat.cast_one,sub_self,mul_zero,
        graphWalkCost_cons,graphWalkCost_nil,add_zero]
      exact abs_nonneg _
    | @cons t s b h' q =>
      have hv : v ∉ Bad := hclean ⟨(v,t),h⟩ (List.mem_cons_self ..)
      have ht : t ∉ Bad := htail ⟨(t,s),h'⟩ (List.mem_cons_self ..)
      have he := hgood v t h hv ht
      simp only [Walk.length_cons,Nat.cast_add,Nat.cast_one,graphWalkCost_cons] at hi ⊢
      nlinarith only [hi,he]

end
end SilverAudit.Transport
