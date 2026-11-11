-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.IntervalExposureBudget

namespace SilverAudit.Tiles
open Bands Set
noncomputable section
set_option maxHeartbeats 6800000

/-- Outside the delayed and lower-boundary cases, an actual child's
eligible root exists in the band and is within the fixed visibility gap. -/
theorem child_visible_of_not_delayed (T : ScheduleTree) (hT : T.Cartesian) (B l r ell : ℝ)
    (hB : 0 ≤ B) (p : List Bool) (b : Bool) (hp : p ∈ T.effectiveVertexBand B l r)
    (hbottom : l+ell<Real.log (T.vertexValue p-B)) (hdelay : ¬T.DelayedChild p b B l ell) :
    p++[b] ∈ T.effectiveOpenBand B l r ∧
      0 ≤ Real.log (T.vertexValue p-B)-Real.log (T.vertexValue (p++[b])-B) ∧
      Real.log (T.vertexValue p-B)-Real.log (T.vertexValue (p++[b])-B) ≤ ell := by
  obtain ⟨hppath,hpB,hplog⟩ := Finset.mem_filter.mp hp
  have hp0 : 0<T.vertexValue p-B := sub_pos.mpr hpB
  have heq : Real.exp (-ell)*(T.vertexValue p-B)=Real.exp (Real.log (T.vertexValue p-B)-ell) := by
    rw [Real.exp_sub,Real.exp_neg,Real.exp_log hp0]
    ring
  have hlower : Real.exp l<Real.exp (Real.log (T.vertexValue p-B)-ell) := Real.exp_lt_exp.mpr (by linarith)
  have hn : Real.exp (Real.log (T.vertexValue p-B)-ell) ≤
      max (max (T.vertexValue (p++[b])-B) 0) (Real.exp l) := by
    unfold ScheduleTree.DelayedChild at hdelay
    rw [heq] at hdelay
    exact le_of_not_gt hdelay
  have hchild : Real.exp (Real.log (T.vertexValue p-B)-ell) ≤ T.vertexValue (p++[b])-B := by
    rcases le_max_iff.mp hn with hh | hh
    · rcases le_max_iff.mp hh with hh | hh
      · exact hh
      · exact False.elim (not_le_of_gt (Real.exp_pos _) hh)
    · exact False.elim (not_le_of_gt hlower hh)
  have hcB : B<T.vertexValue (p++[b]) := by linarith [Real.exp_pos (Real.log (T.vertexValue p-B)-ell)]
  have hcpath := (T.vertexValue_positive_iff hT _).mp (hB.trans_lt hcB)
  have hprio := (T.parent_priority hT p b hcpath).2
  have hlogprio := Real.log_le_log (sub_pos.mpr hcB) (sub_le_sub_right hprio B)
  have hloglow := (Real.le_log_iff_exp_le (sub_pos.mpr hcB)).mpr hchild
  have hlo : l<Real.log (T.vertexValue (p++[b])-B) := by linarith
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hcpath,hcB,hlo.le,hlogprio.trans hplog.2⟩,hlo⟩,
    sub_nonneg.mpr hlogprio,?_⟩
  linarith only [hloglow]

theorem safe_parent_children (T : ScheduleTree) (hT : T.Cartesian) (B Λ η l r ell : ℝ)
    (hB : 0 ≤ B) (p : List Bool) (hp : p ∈ T.effectiveVertexBand B l r)
    (hgood : T.IsJointGood p B Λ η) (hdelayed : p ∉ T.jointDelayedVertices B Λ η l r ell)
    (hbottom : p ∉ T.bottomLayer B l r ell) (hbadchild : p ∉ T.closeBadChildParents B Λ η l r ell) :
    ∀ b : Bool,p++[b] ∈ T.jointGoodVertices (T.effectiveOpenBand B l r) B Λ η ∧
      Real.log (T.vertexValue p-B)-Real.log (T.vertexValue (p++[b])-B) ≤ ell := by
  classical
  intro b
  have hbot : l+ell<Real.log (T.vertexValue p-B) := by
    by_contra hn
    exact hbottom (Finset.mem_filter.mpr ⟨hp,le_of_not_gt hn⟩)
  have hdelay : ¬T.DelayedChild p b B l ell := by
    intro hd
    exact hdelayed (Finset.mem_filter.mpr ⟨hp,hgood,b,hd⟩)
  obtain ⟨hchild,hgap0,hgap⟩ := child_visible_of_not_delayed T hT B l r ell hB p b hp hbot hdelay
  have hchildBand : p++[b] ∈ T.effectiveVertexBand B l r := (Finset.mem_filter.mp hchild).1
  have hchildB := (Finset.mem_filter.mp hchildBand).2.1
  have hcgood : T.IsJointGood (p++[b]) B Λ η := by
    by_contra hn
    exact hbadchild (Finset.mem_filter.mpr ⟨hp,hgood,b,hchildB,hn,hgap⟩)
  exact ⟨Finset.mem_filter.mpr ⟨hchild,hcgood⟩,hgap⟩

end
end SilverAudit.Tiles
