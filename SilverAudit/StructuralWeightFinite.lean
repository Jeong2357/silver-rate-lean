-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ParentWeightCharge

namespace SilverAudit.Bands
open Set
noncomputable section
set_option maxHeartbeats 3600000

def ScheduleTree.jointDelayedVertices (T : ScheduleTree) (B Λ η l r ell : ℝ) : Finset (List Bool) := by
  classical
  exact (T.effectiveVertexBand B l r).filter (fun p => T.IsJointGood p B Λ η ∧ ∃ b : Bool,T.DelayedChild p b B l ell)

def ScheduleTree.bottomLayer (T : ScheduleTree) (B l r L : ℝ) : Finset (List Bool) :=
  (T.effectiveVertexBand B l r).filter (fun p => Real.log (T.vertexValue p-B) ≤ l+L)

def ScheduleTree.closeBadChildParents (T : ScheduleTree) (B Λ η l r ell : ℝ) : Finset (List Bool) := by
  classical
  exact (T.effectiveVertexBand B l r).filter (fun p => T.IsJointGood p B Λ η ∧
    ∃ b : Bool,B<T.vertexValue (p++[b]) ∧ ¬T.IsJointGood (p++[b]) B Λ η ∧
      Real.log (T.vertexValue p-B)-Real.log (T.vertexValue (p++[b])-B) ≤ ell)

def ScheduleTree.badParentGoodChildren (T : ScheduleTree) (B Λ η l r : ℝ) : Finset (List Bool) := by
  classical
  exact (T.effectiveVertexBand B l r).filter (fun v => T.IsJointGood v B Λ η ∧
    ∃ p ∈ T.effectiveVertexBand B l r,¬T.IsJointGood p B Λ η ∧ ∃ b : Bool,v=p++[b])

theorem ScheduleTree.jointDelayed_weight_le (T : ScheduleTree) (B Λ η l r ell : ℝ) :
    (∑ p ∈ T.jointDelayedVertices B Λ η l r ell,T.effectiveWeight B p) ≤
      ∑ p ∈ T.delayedGoodVertices B Λ η l r ell,T.effectiveWeight B p := by
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpband,hgood,hdelay⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpband,hgood.1,hdelay⟩
  · intro p hp hnot
    exact T.effectiveWeight_nonneg B p

theorem ScheduleTree.closeBadChildParents_weight (T : ScheduleTree) (hT : T.Cartesian) (B Λ η l r ell : ℝ)
    (hB : 0 ≤ B) :
    (∑ p ∈ T.closeBadChildParents B Λ η l r ell,T.effectiveWeight B p) ≤
      (∑ p ∈ T.bottomLayer B l r ell,T.effectiveWeight B p)+
        Real.exp (Silver.nu*ell)*(∑ v ∈ T.jointBadVertices (T.effectiveVertexBand B l r) B Λ η,T.effectiveWeight B v) := by
  classical
  apply parent_remainder_weight_budget _ _ _ (T.effectiveWeight B) _ (Real.exp_nonneg _) (T.effectiveWeight_nonneg B)
  intro p hp
  obtain ⟨hpband,hgood,b,hv,hbad,hgap⟩ := Finset.mem_filter.mp hp
  obtain ⟨hppath,hpB,hplog⟩ := Finset.mem_filter.mp hpband
  have hvpos : 0<T.vertexValue (p++[b]) := hB.trans_lt hv
  have hvpath := (T.vertexValue_positive_iff hT _).mp hvpos
  have hpriority := (T.parent_priority hT p b hvpath).2
  have hlogprio := Real.log_le_log (sub_pos.mpr hv) (sub_le_sub_right hpriority B)
  by_cases hvlow : l ≤ Real.log (T.vertexValue (p++[b])-B)
  · right
    refine ⟨b,Finset.mem_filter.mpr ⟨?_,hbad⟩,T.close_child_weight p b B ell hpB hv hgap⟩
    exact Finset.mem_filter.mpr ⟨hvpath,hv,hvlow,hlogprio.trans hplog.2⟩
  · left
    apply Finset.mem_filter.mpr
    exact ⟨hpband,by linarith [lt_of_not_ge hvlow]⟩

theorem ScheduleTree.badParentGoodChildren_weight (T : ScheduleTree) (hT : T.Cartesian) (B Λ η l r : ℝ)
    (hB : 0 ≤ B) :
    (∑ v ∈ T.badParentGoodChildren B Λ η l r,T.effectiveWeight B v) ≤
      2*(∑ p ∈ T.jointBadVertices (T.effectiveVertexBand B l r) B Λ η,T.effectiveWeight B p) := by
  classical
  apply T.children_weight_budget hT B hB
  intro v hv
  obtain ⟨hvband,hgood,p,hpband,hbad,b,rfl⟩ := Finset.mem_filter.mp hv
  exact ⟨p,Finset.mem_filter.mpr ⟨hpband,hbad⟩,b,rfl⟩

end
end SilverAudit.Bands
