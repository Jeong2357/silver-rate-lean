-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ThresholdLayerWeights

namespace SilverAudit.Bands
open Set
noncomputable section
set_option maxHeartbeats 3200000

theorem parent_choice_weight_budget (P V : Finset (List Bool)) (w : List Bool → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hw : ∀ v,0 ≤ w v)
    (hchoose : ∀ p ∈ P,∃ b : Bool,p++[b] ∈ V ∧ w p ≤ C*w (p++[b])) :
    (∑ p ∈ P,w p) ≤ C*(∑ v ∈ V,w v) := by
  classical
  have hex : ∀ p : P,∃ b : Bool,p.val++[b] ∈ V ∧ w p.val ≤ C*w (p.val++[b]) :=
    fun p => hchoose p.val p.property
  choose side hside using hex
  let child : P → List Bool := fun p => p.val++[side p]
  have hinj : Function.Injective child := by
    intro p q heq
    exact Subtype.ext (child_path_injective p.val q.val (side p) (side q) heq)
  have hsum := partial_injective_sum_le (Finset.univ : Finset P) (fun _ => True) child V w
    (fun p hp q hq heq => hinj heq) (fun p hp ht => (hside p).1) (fun v hv => hw v)
  simp only [ite_true] at hsum
  have hbound : (∑ p : P,w p.val) ≤ C*(∑ v ∈ V,w v) := by
    calc
      _ ≤ ∑ p : P,C*w (child p) := Finset.sum_le_sum (fun p _ => (hside p).2)
      _ = C*(∑ p : P,w (child p)) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum hC
  simpa only [Finset.sum_coe_sort] using hbound

theorem parent_remainder_weight_budget (P V L : Finset (List Bool)) (w : List Bool → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hw : ∀ v,0 ≤ w v)
    (hcover : ∀ p ∈ P,p ∈ L ∨ ∃ b : Bool,p++[b] ∈ V ∧ w p ≤ C*w (p++[b])) :
    (∑ p ∈ P,w p) ≤ (∑ p ∈ L,w p)+C*(∑ v ∈ V,w v) := by
  classical
  let Q := P.filter (fun p => ∃ b : Bool,p++[b] ∈ V ∧ w p ≤ C*w (p++[b]))
  have hQ := parent_choice_weight_budget Q V w C hC hw (fun p hp => (Finset.mem_filter.mp hp).2)
  have hsub : P ⊆ L∪Q := by
    intro p hp
    rcases hcover p hp with hL | hchild
    · exact Finset.mem_union_left _ hL
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,hchild⟩)
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp hnot => hw p)
  have hunion := sum_union_le_nonneg L Q w hw
  linarith only [hsum,hunion,hQ]

theorem ScheduleTree.close_child_weight (T : ScheduleTree) (p : List Bool) (b : Bool) (B ell : ℝ)
    (hp : B<T.vertexValue p) (hv : B<T.vertexValue (p++[b]))
    (hgap : Real.log (T.vertexValue p-B)-Real.log (T.vertexValue (p++[b])-B) ≤ ell) :
    T.effectiveWeight B p ≤ Real.exp (Silver.nu*ell)*T.effectiveWeight B (p++[b]) := by
  have htp := sub_pos.mpr hp
  have htv := sub_pos.mpr hv
  have hlog : Real.log (T.vertexValue p-B) ≤ ell+Real.log (T.vertexValue (p++[b])-B) := by linarith
  have hmass := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log htp,Real.exp_add,Real.exp_log htv] at hmass
  have hpow := Real.rpow_le_rpow htp.le hmass Silver.nu_positive.le
  rw [Real.mul_rpow (Real.exp_nonneg _) htv.le,← Real.exp_mul] at hpow
  unfold ScheduleTree.effectiveWeight
  rw [max_eq_left htp.le,max_eq_left htv.le]
  simpa only [mul_comm ell Silver.nu] using hpow

end
end SilverAudit.Bands
