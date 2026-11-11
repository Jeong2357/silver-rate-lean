-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.AncestorAssignmentBudget

namespace SilverAudit.Tiles
open Bands
noncomputable section
set_option maxHeartbeats 7000000

theorem goodPath_cons (T : ScheduleTree) (v : List Bool) (b : Bool) (a : List Bool) (B Λ η : ℝ)
    (hv : T.IsGood v B Λ η) (ha : T.GoodPath (v++[b]) a B Λ η) : T.GoodPath v (b::a) B Λ η := by
  intro j hj
  cases j with
  | zero => simpa only [List.take_zero,List.append_nil] using hv
  | succ j =>
    have hh := ha j (by simp only [List.length_cons] at hj; omega)
    simpa only [List.take_succ_cons,List.append_assoc,List.singleton_append] using hh

theorem good_path_parent_weight : ∃ δ : ℝ,0<δ ∧ ∀ (T : ScheduleTree) (v a : List Bool) (B Λ η : ℝ),
    2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → T.GoodPath v a B Λ η →
      T.effectiveWeight B v ≤ (4:ℝ)^a.length*T.effectiveWeight B (v++a) := by
  obtain ⟨δ,hδ,hparent⟩ := good_edge_parent_weight
  refine ⟨δ,hδ,?_⟩
  intro T v a B Λ η hB hΛ hη hηδ hpath
  induction a generalizing v with
  | nil => simp only [List.length_nil,pow_zero,one_mul,List.append_nil,le_refl]
  | cons b a ih =>
    have htail := hpath.tail
    have hstep := hparent T v b B Λ η hB hΛ hη hηδ hpath.root htail.root
    calc
      _ ≤ 4*T.effectiveWeight B (v++[b]) := hstep
      _ ≤ 4*((4:ℝ)^a.length*T.effectiveWeight B ((v++[b])++a)) :=
        mul_le_mul_of_nonneg_left (ih (v++[b]) htail) (by norm_num)
      _ = _ := by simp only [List.length_cons,pow_succ,List.append_assoc,List.singleton_append]; ring

/-- A missing or nongood descendant has a first exceptional ancestor.
Every edge before it still has two actual good endpoints, so the
ancestor's weight can be charged to the exception at its literal depth. -/
theorem descendant_failure_exception (T : ScheduleTree) (hT : T.Cartesian) (B Λ η l r ell : ℝ)
    (hB : 0 ≤ B) (v a : List Bool)
    (hv : v ∈ T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η)
    (hfail : v++a ∉ T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η) :
    ∃ q : List Bool,q.length ≤ a.length ∧ v++q ∈ successorExceptions T B Λ η l r ell ∧ T.GoodPath v q B Λ η := by
  classical
  induction a generalizing v with
  | nil => exact False.elim (hfail (by simpa only [List.append_nil] using hv))
  | cons b a ih =>
    by_cases hbad : v ∈ successorExceptions T B Λ η l r ell
    · refine ⟨[],by simp,by simpa only [List.append_nil] using hbad,?_⟩
      intro j hj
      have hj0 : j=0 := by simp only [List.length_nil] at hj; omega
      subst j
      simpa only [List.take_zero,List.append_nil] using (Finset.mem_filter.mp hv).2.1
    · have hsafe := safe_successor_good T hT B Λ η l r ell hB v (Finset.mem_filter.mp hv).1 hbad
      have hchild := hsafe.2.1 b
      have hchildFail : (v++[b])++a ∉ T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η := by
        simpa only [List.append_assoc,List.singleton_append] using hfail
      obtain ⟨q,hq,hend,hpath⟩ := ih (v++[b]) hchild hchildFail
      refine ⟨b::q,by simp only [List.length_cons]; omega,?_,?_⟩
      · simpa only [List.append_assoc,List.singleton_append] using hend
      · exact goodPath_cons T v b q B Λ η (Finset.mem_filter.mp hv).2.1 hpath

def missingDescendantRoots (S Outer : Finset (List Bool)) (n : ℕ) : Finset (List Bool) := by
  classical
  exact S.filter (fun v => ∃ a : List Bool,a.length ≤ n ∧ v++a ∉ Outer)

theorem descendant_exception_weight : ∃ δ : ℝ,0<δ ∧ ∀ (T : ScheduleTree) (S : Finset (List Bool))
    (B Λ η l r ell : ℝ) (n : ℕ),T.Cartesian → 2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ →
    S ⊆ T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η →
    (∑ v ∈ missingDescendantRoots S (T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η) n,T.effectiveWeight B v) ≤
      (8:ℝ)^n*(∑ p ∈ successorExceptions T B Λ η l r ell,T.effectiveWeight B p) := by
  obtain ⟨δ,hδ,hpath⟩ := good_path_parent_weight
  refine ⟨δ,hδ,?_⟩
  intro T S B Λ η l r ell n hT hB hΛ hη hηδ hS
  classical
  have hassign : ∀ v ∈ missingDescendantRoots S (T.jointGoodVertices (T.effectiveVertexBand B l r) B Λ η) n,
      ∃ q : List Bool,q.length ≤ n ∧ v++q ∈ successorExceptions T B Λ η l r ell ∧
        T.effectiveWeight B v ≤ (4:ℝ)^q.length*T.effectiveWeight B (v++q) := by
    intro v hv
    obtain ⟨hvS,a,ha,hfail⟩ := Finset.mem_filter.mp hv
    obtain ⟨q,hq,hend,hgood⟩ := descendant_failure_exception T hT B Λ η l r ell (by linarith) v a (hS hvS) hfail
    exact ⟨q,hq.trans ha,hend,hpath T v q B Λ η hB hΛ hη hηδ hgood⟩
  have hfinite := ancestor_assignment_budget _ _ (T.effectiveWeight B) n (T.effectiveWeight_nonneg B) hassign
  have hmass : 0 ≤ ∑ p ∈ successorExceptions T B Λ η l r ell,T.effectiveWeight B p :=
    Finset.sum_nonneg (fun p hp => T.effectiveWeight_nonneg B p)
  exact hfinite.trans (mul_le_mul_of_nonneg_right (ancestor_depth_loss_bound n) hmass)

end
end SilverAudit.Tiles
