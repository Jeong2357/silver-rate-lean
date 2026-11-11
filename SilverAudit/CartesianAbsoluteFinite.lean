-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CartesianParentCover

namespace SilverAudit.Bands
open Set
noncomputable section
set_option maxHeartbeats 3200000

theorem ScheduleTree.vertexLogBand_mono (T : ScheduleTree) (l r L H : ℝ) (hLl : L ≤ l) (hrH : r ≤ H) :
    T.vertexLogBand l r ⊆ T.vertexLogBand L H := by
  intro p hp
  obtain ⟨hv,hlog⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hv,hLl.trans hlog.1,hlog.2.trans hrH⟩

/-- Finite absolute-gain accounting for the actual tree. Every exceptional
vertex is charged through the proved band/parent/frontier partition. -/
theorem cartesian_absolute_band_finite : ∃ c > 0,∃ G > 0,
    ∀ (T : ScheduleTree) (l r L H B Λ η A F Q D : ℝ),T.Cartesian →
    L ≤ l → r ≤ H → 2 ≤ B → 0 ≤ Λ → 0 < η → η ≤ 1 →
    (∀ p ∈ T.vertexLogBand L H,B < T.vertexValue p) →
    (∑ p ∈ T.vertexLogBand L H,T.splitExcess p B Λ) ≤ A →
    (∑ p ∈ T.frontierPaths (Real.exp H),T.effectiveWeight B p) ≤ F →
    (∑ p ∈ T.goodParentVertices (T.vertexLogBand l r) B Λ η,T.effectiveWeight B p*max (T.splitGain p B Λ) 0) ≤ Q →
    |∑ p ∈ T.vertexLogBand l r,T.effectiveWeight B p*T.splitGain p B Λ| ≤ D →
    (∑ p ∈ T.vertexLogBand l r,T.effectiveWeight B p*|T.splitGain p B Λ|) ≤
      2*(Q+G*(3*(A/(c*η^2))+F+A))+D := by
  obtain ⟨c,hc,hbad⟩ := cartesian_bad_weight_budget
  obtain ⟨G,hG,hgain⟩ := cartesian_gain_abs_control
  refine ⟨c,hc,G,hG,fun T l r L H B Λ η A F Q D hT hLl hrH hB hΛ hη hη1 hsteps hE hF hQ hD => ?_⟩
  classical
  let S := T.vertexLogBand l r
  let P := T.vertexLogBand L H
  let good := T.goodParentVertices S B Λ η
  let rest := S\good
  have hSP : S ⊆ P := T.vertexLogBand_mono l r L H hLl hrH
  have hgood : good ⊆ S := Finset.filter_subset _ _
  have hrestP : rest ⊆ P := fun v hv => hSP (Finset.mem_sdiff.mp hv).1
  have hES : (∑ p ∈ S,T.splitExcess p B Λ) ≤ A := by
    calc
      _ ≤ ∑ p ∈ P,T.splitExcess p B Λ := Finset.sum_le_sum_of_subset_of_nonneg hSP
        (fun p hp hnot => T.splitExcess_nonneg p B Λ hB hΛ (hsteps p hp))
      _ ≤ A := hE
  have hERest : (∑ p ∈ rest,T.splitExcess p B Λ) ≤ A := by
    calc
      _ ≤ ∑ p ∈ P,T.splitExcess p B Λ := Finset.sum_le_sum_of_subset_of_nonneg hrestP
        (fun p hp hnot => T.splitExcess_nonneg p B Λ hB hΛ (hsteps p hp))
      _ ≤ A := hE
  have hbadS := hbad T S B Λ η A hB hΛ hη hη1 (fun p hp => hsteps p (hSP hp)) hES
  have hbadP := hbad T P B Λ η A hB hΛ hη hη1 hsteps hE
  have hcover := cartesian_band_parent_cover T hT l r L H B Λ η hLl hrH
  have hweight := cartesian_remainder_weight_bound T hT B (by linarith) rest
    (T.badVertices S B Λ η) (T.frontierPaths (Real.exp H)) (T.badVertices P B Λ η) hcover
  have hweightRest : (∑ p ∈ rest,T.effectiveWeight B p) ≤ 3*(A/(c*η^2))+F := by linarith
  have hrestAbs := absolute_gain_from_excess rest (T.effectiveWeight B) (fun p => T.splitGain p B Λ)
    (fun p => T.splitExcess p B Λ) G (3*(A/(c*η^2))+F) A hG.le
    (fun p hp => hgain T p B Λ hB hΛ (hsteps p (hrestP hp))) hweightRest hERest
  have hb := absolute_gain_from_partition S good (T.effectiveWeight B) (fun p => T.splitGain p B Λ)
    Q (G*(3*(A/(c*η^2))+F+A)) D hgood (fun p hp => T.effectiveWeight_nonneg B p) hQ hrestAbs hD
  exact hb

end
end SilverAudit.Bands
