-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ProtectedMaskGeometry
import SilverAudit.LogisticMaskVariation

namespace SilverAudit.Transport
open Bands SimpleGraph
open scoped Classical
noncomputable section
set_option maxHeartbeats 9000000

theorem graphBadDistance_lipschitz_walk {α : Type*} [Fintype α] (G : SimpleGraph α)
    (Bad : Finset α) (z : α → ℝ) (hreach : ∀ v : α,∃ b ∈ Bad,G.Reachable v b)
    {v b : α} (p : G.Walk v b) :
    |graphBadDistance G Bad z v-graphBadDistance G Bad z b| ≤ graphWalkCost z p := by
  induction p with
  | nil => simp only [sub_self,abs_zero,graphWalkCost_nil,le_refl]
  | @cons v t b h p ih =>
    have hh := graphBadDistance_lipschitz_edge G Bad z h (hreach v) (hreach t)
    exact (abs_sub_le (graphBadDistance G Bad z v) (graphBadDistance G Bad z t) (graphBadDistance G Bad z b)).trans
      ((add_le_add hh ih).trans (by rw [graphWalkCost_cons]))

theorem graphWalkCost_length_upper {α : Type*} {G : SimpleGraph α} (z : α → ℝ) (ell : ℝ)
    {v b : α} (p : G.Walk v b) (hcost : ∀ d ∈ p.darts,|z d.fst-z d.snd| ≤ ell) :
    graphWalkCost z p ≤ ell*p.length := by
  induction p with
  | nil => simp only [graphWalkCost_nil,Walk.length_nil,Nat.cast_zero,mul_zero,le_refl]
  | @cons v t b h p ih =>
    have hhead := hcost ⟨(v,t),h⟩ (List.mem_cons_self ..)
    have htail := ih (fun d hd => hcost d (List.mem_cons_of_mem _ hd))
    simp only [graphWalkCost_cons,Walk.length_cons,Nat.cast_add,Nat.cast_one]
    nlinarith only [hhead,htail]

theorem good_forest_edge_upper : ∃ δ : ℝ,0<δ ∧ ∀ (T : ScheduleTree) (V : Finset (List Bool))
    (B Λ η ell : ℝ),2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → Real.log Silver.rho<ell →
    ∀ v t : V,(bandForestGraph V).Adj v t → T.IsGood v.val B Λ η → T.IsGood t.val B Λ η →
      |Real.log (T.vertexValue v.val-B)-Real.log (T.vertexValue t.val-B)| ≤ 2*ell := by
  obtain ⟨δ,hδ,hconstants⟩ := good_forest_edge_constants
  refine ⟨δ,hδ,?_⟩
  intro T V B Λ η ell hB hΛ hη hηδ hell
  have hchild : ∀ v t : V,v.val ≠ [] → v.val.dropLast=t.val → T.IsGood v.val B Λ η → T.IsGood t.val B Λ η →
      |Real.log (T.vertexValue v.val-B)-Real.log (T.vertexValue t.val-B)| ≤ 2*ell := by
    intro v t hvne hp hv ht
    have heq : t.val++[v.val.getLast hvne]=v.val := by rw [← hp]; exact List.dropLast_append_getLast hvne
    have hh := hconstants T t.val (v.val.getLast hvne) B Λ η hB hΛ hη hηδ ht (by rwa [heq])
    rw [heq] at hh
    have hnonneg : 0 ≤ Real.log (T.vertexValue t.val-B)-Real.log (T.vertexValue v.val-B) := by
      linarith only [hh.1,Silver.log_rho_positive]
    rw [abs_sub_comm,abs_of_nonneg hnonneg]
    linarith only [hh.2.1,hell]
  intro v t hadj hv ht
  rcases hadj with h | h
  · exact hchild v t h.1 h.2 hv ht
  · rw [abs_sub_comm]
    exact hchild t v h.1 h.2 ht hv

end
end SilverAudit.Transport
