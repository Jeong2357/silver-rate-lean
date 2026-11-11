-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ExteriorIntervalBounds

namespace SilverAudit.Bands
open Set
noncomputable section
set_option maxHeartbeats 3400000

def ScheduleTree.jointParentSubset (T : ScheduleTree) (S : Finset (List Bool)) (B Λ η : ℝ) : Finset (List Bool) := by
  classical
  exact S.filter (fun v => ∃ p : List Bool,∃ b : Bool,v=p++[b] ∧ T.IsJointGood p B Λ η)

/-- A joint-good vertex whose parent is not joint-good is charged to a
bad parent in the band or to an actual upper-cut frontier interval. -/
theorem joint_parent_cover (T : ScheduleTree) (hT : T.Cartesian) (S : Finset (List Bool)) (B Λ η l r : ℝ)
    (hB : 0 ≤ B) (hS : S ⊆ T.effectiveVertexBand B l r) (hgood : ∀ v ∈ S,T.IsJointGood v B Λ η) :
    ∀ v ∈ S,v ∈ T.jointParentSubset S B Λ η ∨ v ∈ T.frontierPaths (B+Real.exp r) ∨
      ∃ p ∈ T.jointBadVertices (T.effectiveVertexBand B l r) B Λ η,∃ b : Bool,v=p++[b] := by
  classical
  intro v hv
  by_cases hparent : ∃ p : List Bool,∃ b : Bool,v=p++[b] ∧ T.IsJointGood p B Λ η
  · exact Or.inl (Finset.mem_filter.mpr ⟨hv,hparent⟩)
  · obtain ⟨hvpath,hvB,hvlog⟩ := Finset.mem_filter.mp (hS hv)
    have hvhi := (Real.log_le_iff_le_exp (sub_pos.mpr hvB)).mp hvlog.2
    have hvθ : T.vertexValue v ≤ B+Real.exp r := by linarith
    by_cases hvroot : v=[]
    · subst v
      exact Or.inr (Or.inl (T.frontier_root_mem (B+Real.exp r) hvθ))
    · obtain ⟨p,b,rfl⟩ := exists_parent_path v hvroot
      have hpriority := T.parent_priority hT p b hvpath
      have hpB : B<T.vertexValue p := hvB.trans_le hpriority.2
      have hbad : ¬T.IsJointGood p B Λ η := fun hg => hparent ⟨p,b,rfl,hg⟩
      by_cases hpband : p ∈ T.effectiveVertexBand B l r
      · exact Or.inr (Or.inr ⟨p,Finset.mem_filter.mpr ⟨hpband,hbad⟩,b,rfl⟩)
      · have hplow : l ≤ Real.log (T.vertexValue p-B) :=
          hvlog.1.trans (Real.log_le_log (sub_pos.mpr hvB) (sub_le_sub_right hpriority.2 B))
        have hphi : r<Real.log (T.vertexValue p-B) := by
          by_contra hn
          exact hpband (Finset.mem_filter.mpr ⟨hpriority.1,hpB,hplow,le_of_not_gt hn⟩)
        have hpθ : B+Real.exp r<T.vertexValue p := by
          have hh := (Real.lt_log_iff_exp_lt (sub_pos.mpr hpB)).mp hphi
          linarith
        exact Or.inr (Or.inl (T.frontier_child_mem hT (B+Real.exp r) p b hvpath hpθ hvθ))

theorem joint_parent_remainder_weight (T : ScheduleTree) (hT : T.Cartesian) (S : Finset (List Bool)) (B Λ η l r : ℝ)
    (hB : 0 ≤ B) (hS : S ⊆ T.effectiveVertexBand B l r) (hgood : ∀ v ∈ S,T.IsJointGood v B Λ η) :
    (∑ v ∈ S,T.effectiveWeight B v) ≤
      (∑ v ∈ T.jointParentSubset S B Λ η,T.effectiveWeight B v)+
      (∑ v ∈ T.frontierPaths (B+Real.exp r),T.effectiveWeight B v)+
      2*(∑ p ∈ T.jointBadVertices (T.effectiveVertexBand B l r) B Λ η,T.effectiveWeight B p) :=
  cartesian_remainder_weight_bound T hT B hB S (T.jointParentSubset S B Λ η)
    (T.frontierPaths (B+Real.exp r)) (T.jointBadVertices (T.effectiveVertexBand B l r) B Λ η)
    (joint_parent_cover T hT S B Λ η l r hB hS hgood)

theorem tolerance_inverse (u a c A : ℝ) (hu : 0<u) : A/(u^(-a)*c)=(A/c)*u^a := by
  rw [mul_comm (u^(-a)) c,div_mul_eq_div_div,Real.rpow_neg hu.le,div_inv_eq_mul]

end
end SilverAudit.Bands
