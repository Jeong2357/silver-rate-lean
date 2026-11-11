-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.NegativeShadowBudget
import Mathlib.Algebra.Order.Field.GeomSum

namespace SilverAudit.Bands
open Set
noncomputable section
set_option maxHeartbeats 3800000

theorem finite_geometric_subset_bound (S : Finset ℕ) (q : ℝ) (hq : 0 ≤ q) (hq1 : q<1) :
    (∑ j ∈ S,q^j) ≤ 1/(1-q) := by
  have hsub : S ⊆ Finset.Ico 0 (S.sup id+1) := by
    intro j hj
    exact Finset.mem_Ico.mpr ⟨Nat.zero_le _,Nat.lt_succ_of_le (Finset.le_sup (f:=id) hj)⟩
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj hnot => pow_nonneg hq j)
  have hg := geom_sum_Ico_le_of_lt_one (m:=0) (n:=S.sup id+1) hq hq1
  simpa only [pow_zero] using hs.trans hg

/-- Arbitrarily many good vertices down one right branch have total
effective weight at most four times the starting parent's weight. -/
theorem right_branch_weight_budget : ∃ δ : ℝ,0<δ ∧ ∀ (T : ScheduleTree) (p : List Bool) (b : Bool)
    (V : Finset (List Bool)) (B Λ η : ℝ),T.Cartesian → 2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ →
    (∀ v ∈ V,∃ j : ℕ,v=(p++[b])++List.replicate j true ∧ T.GoodPath (p++[b]) (List.replicate j true) B Λ η) →
    (∑ v ∈ V,T.effectiveWeight B v) ≤ 4*T.effectiveWeight B p := by
  obtain ⟨δ,hδ,hcontract⟩ := good_path_contraction
  refine ⟨δ,hδ,fun T p b V B Λ η hT hB hΛ hη hηδ hpaths => ?_⟩
  classical
  have hex : ∀ v : V,∃ j : ℕ,v.val=(p++[b])++List.replicate j true ∧
      T.GoodPath (p++[b]) (List.replicate j true) B Λ η := fun v => hpaths v.val v.property
  choose index hindex using hex
  have hinj : Function.Injective index := by
    intro v w h
    apply Subtype.ext
    exact (hindex v).1.trans (by rw [h]; exact (hindex w).1.symm)
  have hpoint : ∀ v : V,T.effectiveWeight B v.val ≤ (3/4:ℝ)^(index v)*T.effectiveWeight B p := by
    intro v
    have hc := (hcontract T (p++[b]) (List.replicate (index v) true) B Λ η hB hΛ hη hηδ (hindex v).2).1
    rw [List.length_replicate,← (hindex v).1] at hc
    exact hc.trans (mul_le_mul_of_nonneg_left (T.child_weight_le hT B (by linarith) p b) (by positivity))
  let J := Finset.univ.image index
  have hsum : (∑ v : V,(3/4:ℝ)^(index v))=∑ j ∈ J,(3/4:ℝ)^j := by
    exact (Finset.sum_image (fun v hv w hw heq => hinj heq)).symm
  have hgeom : (∑ v : V,(3/4:ℝ)^(index v)) ≤ 4 := by
    rw [hsum]
    have hh := finite_geometric_subset_bound J (3/4) (by norm_num) (by norm_num)
    norm_num at hh
    exact hh
  have hbound : (∑ v : V,T.effectiveWeight B v.val) ≤ 4*T.effectiveWeight B p := by
    calc
      _ ≤ ∑ v : V,(3/4:ℝ)^(index v)*T.effectiveWeight B p := Finset.sum_le_sum (fun v _ => hpoint v)
      _ = (∑ v : V,(3/4:ℝ)^(index v))*T.effectiveWeight B p := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hgeom (T.effectiveWeight_nonneg B p)
  simpa only [Finset.sum_coe_sort] using hbound

def ScheduleTree.GuardedRightBranch (T : ScheduleTree) (p v : List Bool) (B Λ η : ℝ) : Prop :=
  v=p ∨ ∃ b : Bool,∃ j : ℕ,v=(p++[b])++List.replicate j true ∧
    T.GoodPath (p++[b]) (List.replicate j true) B Λ η

theorem guarded_right_branches_budget : ∃ δ : ℝ,0<δ ∧ ∀ (T : ScheduleTree) (p : List Bool)
    (V : Finset (List Bool)) (B Λ η : ℝ),T.Cartesian → 2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ →
    (∀ v ∈ V,T.GuardedRightBranch p v B Λ η) →
    (∑ v ∈ V,T.effectiveWeight B v) ≤ 9*T.effectiveWeight B p := by
  obtain ⟨δ,hδ,hbranch⟩ := right_branch_weight_budget
  refine ⟨δ,hδ,fun T p V B Λ η hT hB hΛ hη hηδ hcover => ?_⟩
  classical
  let F := fun b : Bool => V.filter (fun v => ∃ j : ℕ,v=(p++[b])++List.replicate j true ∧
    T.GoodPath (p++[b]) (List.replicate j true) B Λ η)
  have hf := hbranch T p false (F false) B Λ η hT hB hΛ hη hηδ (fun v hv => (Finset.mem_filter.mp hv).2)
  have ht := hbranch T p true (F true) B Λ η hT hB hΛ hη hηδ (fun v hv => (Finset.mem_filter.mp hv).2)
  have hsub : V ⊆ ({p}∪F false)∪F true := by
    intro v hv
    rcases hcover v hv with hroot | ⟨b,j,hEq,hpath⟩
    · subst v
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self p))
    · cases b
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv,j,hEq,hpath⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv,j,hEq,hpath⟩)
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v hv hnot => T.effectiveWeight_nonneg B v)
  have ho := sum_union_le_nonneg ({p}∪F false) (F true) (T.effectiveWeight B) (T.effectiveWeight_nonneg B)
  have hi := sum_union_le_nonneg {p} (F false) (T.effectiveWeight B) (T.effectiveWeight_nonneg B)
  simp only [Finset.sum_singleton] at hi
  linarith only [hs,ho,hi,hf,ht]

theorem sum_covered_weight {α β : Type*} (V : Finset α) (P : Finset β) (R : β → α → Prop)
    [∀ p,DecidablePred (R p)] (w : α → ℝ) (W : β → ℝ) (C : ℝ)
    (hw : ∀ v,0 ≤ w v) (hcover : ∀ v ∈ V,∃ p ∈ P,R p v)
    (hbudget : ∀ p ∈ P,(∑ v ∈ V.filter (R p),w v) ≤ C*W p) :
    (∑ v ∈ V,w v) ≤ C*(∑ p ∈ P,W p) := by
  have hpoint : ∀ v ∈ V,w v ≤ ∑ p ∈ P,if R p v then w v else 0 := by
    intro v hv
    obtain ⟨p,hp,hR⟩ := hcover v hv
    have hh := Finset.single_le_sum (s:=P) (f:=fun p => if R p v then w v else 0)
      (fun q hq => by split_ifs <;> first | exact hw v | rfl) hp
    simpa only [if_pos hR] using hh
  have hs := Finset.sum_le_sum hpoint
  rw [Finset.sum_comm] at hs
  have hb := Finset.sum_le_sum (s:=P) (fun p hp => hbudget p hp)
  simp only [Finset.sum_filter] at hb
  rw [← Finset.mul_sum] at hb
  exact hs.trans hb

end
end SilverAudit.Bands
