-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RefinementLemma

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 2400000

/-- A chronological binary tree retains every actual signed step in its
inorder schedule, including the nonpositive leaf intervals. -/
inductive ScheduleTree where
  | leaf : List ℝ → ScheduleTree
  | node : ScheduleTree → ℝ → ScheduleTree → ScheduleTree

def ScheduleTree.schedule : ScheduleTree → List ℝ
  | .leaf xs => xs
  | .node left q right => left.schedule++q::right.schedule

/-- At every vertex choose the largest positive step and its earliest
chronological occurrence. This is the paper's exact Cartesian-tree rule. -/
def ScheduleTree.Cartesian : ScheduleTree → Prop
  | .leaf xs => ∀ x ∈ xs,x ≤ 0
  | .node left q right => left.Cartesian ∧ right.Cartesian ∧ 0 < q ∧
      (∀ x ∈ left.schedule,x < q) ∧ (∀ x ∈ right.schedule,x ≤ q)

theorem exists_first_positive_max (xs : List ℝ) (hx : ∃ x ∈ xs,0 < x) :
    ∃ (left right : List ℝ) (q : ℝ),xs=left++q::right ∧ 0 < q ∧
      (∀ x ∈ left,x < q) ∧ (∀ x ∈ right,x ≤ q) := by
  induction xs with
  | nil => simpa using hx
  | cons x xs ih =>
    by_cases hxs : ∃ y ∈ xs,0 < y
    · obtain ⟨left,right,q,heq,hq,hl,hr⟩ := ih hxs
      by_cases hxq : x<q
      · refine ⟨x::left,right,q,?_,hq,?_,hr⟩
        · simp only [List.cons_append,heq]
        · intro y hy
          rcases List.mem_cons.mp hy with hh | hh
          · simpa only [hh] using hxq
          · exact hl y hh
      · have hqx : q ≤ x := le_of_not_gt hxq
        refine ⟨[],xs,x,by simp,lt_of_lt_of_le hq hqx,by simp,?_⟩
        intro y hy
        rw [heq] at hy
        rcases List.mem_append.mp hy with hh | hh
        · exact (hl y hh).le.trans hqx
        · rcases List.mem_cons.mp hh with hh | hh
          · simpa only [hh] using hqx
          · exact (hr y hh).trans hqx
    · have hnonpos : ∀ y ∈ xs,y ≤ 0 := by
        intro y hy
        by_contra hn
        exact hxs ⟨y,hy,lt_of_not_ge hn⟩
      have hxp : 0 < x := by
        obtain ⟨y,hy,hyp⟩ := hx
        rcases List.mem_cons.mp hy with hh | hh
        · simpa only [hh] using hyp
        · exact False.elim (not_lt_of_ge (hnonpos y hh) hyp)
      exact ⟨[],xs,x,by simp,hxp,by simp,fun y hy => (hnonpos y hy).trans hxp.le⟩

/-- Every actual signed schedule has a Cartesian tree; neither the tree nor
its recursive maximal-pivot property is assumed. -/
theorem exists_cartesian_tree (xs : List ℝ) : ∃ T : ScheduleTree,T.schedule=xs ∧ T.Cartesian := by
  have hall : ∀ n : ℕ,∀ xs : List ℝ,xs.length=n → ∃ T : ScheduleTree,T.schedule=xs ∧ T.Cartesian := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro xs hlen
      by_cases hpos : ∃ x ∈ xs,0 < x
      · obtain ⟨left,right,q,heq,hq,hl,hr⟩ := exists_first_positive_max xs hpos
        have hlength : left.length+1+right.length=n := by
          simpa only [heq,List.length_append,List.length_cons,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hlen
        have hleft : left.length<n := by omega
        have hright : right.length<n := by omega
        obtain ⟨L,hL,hLC⟩ := ih left.length hleft left rfl
        obtain ⟨R,hR,hRC⟩ := ih right.length hright right rfl
        refine ⟨.node L q R,?_,hLC,hRC,hq,?_,?_⟩
        · simp only [ScheduleTree.schedule,hL,hR,← heq]
        · simpa only [hL] using hl
        · simpa only [hR] using hr
      · refine ⟨.leaf xs,rfl,?_⟩
        intro x hx
        by_contra hn
        exact hpos ⟨x,hx,lt_of_not_ge hn⟩
  exact hall xs.length xs rfl

def cartesianTree (xs : List ℝ) : ScheduleTree := (exists_cartesian_tree xs).choose

theorem cartesianTree_schedule (xs : List ℝ) : (cartesianTree xs).schedule=xs :=
  (exists_cartesian_tree xs).choose_spec.1

theorem cartesianTree_valid (xs : List ℝ) : (cartesianTree xs).Cartesian :=
  (exists_cartesian_tree xs).choose_spec.2

end
end SilverAudit.Bands
