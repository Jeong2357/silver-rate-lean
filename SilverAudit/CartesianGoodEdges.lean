-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CartesianSplit
import SilverAudit.GoodEdges

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 2800000

def ScheduleTree.IsGood (T : ScheduleTree) (p : List Bool) (B Λ η : ℝ) : Prop :=
  B < T.vertexValue p ∧
    (Real.log (T.paddedMass (p++[false]) B Λ/(Silver.rho*(T.vertexValue p-B))))^2+
      (Real.log (T.paddedMass (p++[true]) B Λ/(Silver.rho*(T.vertexValue p-B))))^2 ≤ η^2 ∧
    T.paddedMass (p++[false]) B Λ+T.paddedMass (p++[true]) B Λ+(T.vertexValue p-B)-T.paddedMass p B Λ ≤
      η*(T.vertexValue p-B)

def ScheduleTree.goodPivot (T : ScheduleTree) (p : List Bool) (B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hg : T.IsGood p B Λ η) : GoodPivot η where
  a := T.paddedMass (p++[false]) B Λ
  b := T.paddedMass (p++[true]) B Λ
  t := T.vertexValue p-B
  z := T.paddedMass p B Λ
  ell := T.paddedMass (p++[false]) B Λ+T.paddedMass (p++[true]) B Λ+(T.vertexValue p-B)-T.paddedMass p B Λ
  a_positive := (T.actual_split_masses p B Λ hB hΛ hg.1).1
  b_positive := (T.actual_split_masses p B Λ hB hΛ hg.1).2.1
  scale_positive := sub_pos.mpr hg.1
  parent_positive := (T.actual_split_masses p B Λ hB hΛ hg.1).1.trans_le
    (T.actual_split_masses p B Λ hB hΛ hg.1).2.2.2.1
  log_bound := hg.2.1
  deficit_nonnegative := sub_nonneg.mpr (T.actual_split_masses p B Λ hB hΛ hg.1).2.2.2.2.1
  deficit_small := hg.2.2
  parent_identity := by ring

/-- Uniform good-edge comparisons on the actual constructed Cartesian tree,
with the terminal parameters and common child interval masses proved literally. -/
theorem cartesian_good_edges : ∃ C > 0,∃ δ > 0,∀ (T : ScheduleTree) (p : List Bool) (b : Bool) (B Λ η : ℝ),
    2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → T.IsGood p B Λ η → T.IsGood (p++[b]) B Λ η →
    |(T.vertexValue (p++[b])-B)/(T.vertexValue p-B)-Silver.rho⁻¹| ≤ C*η ∧
    |Real.log (T.vertexValue p-B)-Real.log (T.vertexValue (p++[b])-B)-Real.log Silver.rho| ≤ C*η ∧
    |T.effectiveWeight B (p++[b])/T.effectiveWeight B p-1/2| ≤ C*η := by
  obtain ⟨C,hC,δ,hδ,hbound⟩ := good_edges
  refine ⟨C,hC,δ,hδ,fun T p b B Λ η hB hΛ hη hηδ hp hv => ?_⟩
  let P := T.goodPivot p B Λ η hB hΛ hp
  let V := T.goodPivot (p++[b]) B Λ η hB hΛ hv
  have hmass : V.z=P.a ∨ V.z=P.b := by
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hh := hbound η hη hηδ P V hmass
  simpa only [P,V,ScheduleTree.goodPivot,ScheduleTree.effectiveWeight,
    max_eq_left (sub_nonneg.mpr hp.1.le),max_eq_left (sub_nonneg.mpr hv.1.le)] using hh

end
end SilverAudit.Bands
