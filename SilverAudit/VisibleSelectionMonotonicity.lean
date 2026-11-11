-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ExposedTileScoreBudget

namespace SilverAudit.Tiles
open Bands MeasureTheory Set
noncomputable section
set_option maxHeartbeats 6500000

theorem VisibleTilePair.change_selection {T : ScheduleTree} {Outer A A' : Finset (List Bool)}
    {u B Λ η L y : ℝ} {I J : CutBlock} (h : VisibleTilePair T Outer A u B Λ η L y I J)
    (hselected : I.gap ∈ A') : VisibleTilePair T Outer A' u B Λ η L y I J :=
  ⟨hselected,h.descendants,h.neighbor,h.neighbor_left,h.neighbor_right,h.noncancelling,
    h.chronological,h.visible,h.window⟩

theorem VisibleTilePair.mono {T : ScheduleTree} {Outer A A' : Finset (List Bool)}
    {u B Λ η L y : ℝ} {I J : CutBlock} (h : VisibleTilePair T Outer A u B Λ η L y I J)
    (hsub : A ⊆ A') : VisibleTilePair T Outer A' u B Λ η L y I J := h.change_selection (hsub h.selected)

theorem adjacentPositiveScore_keep_mono (keep keep' : CutBlock → CutBlock → Prop)
    (score : CutBlock → CutBlock → ℝ) (Is : List CutBlock) (hkeep : ∀ I J,keep I J → keep' I J) :
    adjacentPositiveScore keep score Is ≤ adjacentPositiveScore keep' score Is := by
  classical
  induction Is using List.twoStepInduction with
  | nil => exact le_rfl
  | singleton I => exact le_rfl
  | cons_cons I J Is ih ihOne =>
    rw [adjacentPositiveScore,adjacentPositiveScore]
    have hterm : (if keep I J then max (score I J) 0 else 0) ≤ (if keep' I J then max (score I J) 0 else 0) := by
      by_cases hk : keep I J
      · rw [if_pos hk,if_pos (hkeep I J hk)]
      · rw [if_neg hk]
        split_ifs
        · exact le_max_right _ _
        · exact le_rfl
    exact add_le_add hterm (ihOne J)

theorem visible_active_start_change (T : ScheduleTree) (Outer A A' : Finset (List Bool))
    (u B Λ η L y : ℝ) (v : List Bool) (hv : v ∈ A')
    (hy : v ∈ activeStartVertices T (B+Real.exp y) (VisibleTilePair T Outer A u B Λ η L y)) :
    v ∈ activeStartVertices T (B+Real.exp y) (VisibleTilePair T Outer A' u B Λ η L y) := by
  classical
  obtain ⟨p,hp,heq⟩ := Finset.mem_image.mp hy
  have hh := activeCutPairs_mem T _ _ p hp
  have hselected : p.1.gap ∈ A' := by rw [heq]; exact hv
  have hvis := hh.2.change_selection hselected
  have hp' : p ∈ activeCutPairs T (B+Real.exp y) (VisibleTilePair T Outer A' u B Λ η L y) := by
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hh.1,hvis⟩
  exact Finset.mem_image.mpr ⟨p,hp',heq⟩

/-- Exposure of a retained vertex is unchanged when other starting
vertices are removed. This permits the actual admissible-set restriction. -/
theorem visibleStartSet_selection_eq (T : ScheduleTree) (Outer A A' : Finset (List Bool))
    (u B Λ η L : ℝ) (v : List Bool) (hv : v ∈ A) (hv' : v ∈ A') :
    visibleStartSet T Outer A u B Λ η L v=visibleStartSet T Outer A' u B Λ η L v := by
  ext y
  exact ⟨visible_active_start_change T Outer A A' u B Λ η L y v hv',
    visible_active_start_change T Outer A' A u B Λ η L y v hv⟩

theorem visibleExposureMass_selection_eq (T : ScheduleTree) (Outer A A' : Finset (List Bool))
    (u B Λ η L l r : ℝ) (v : List Bool) (hlr : l ≤ r) (hv : v ∈ A) (hv' : v ∈ A') :
    visibleExposureMass T Outer A u B Λ η L l r v=visibleExposureMass T Outer A' u B Λ η L l r v := by
  rw [visibleExposureMass_eq_setIntegral T Outer A u B Λ η L l r v hlr,
    visibleExposureMass_eq_setIntegral T Outer A' u B Λ η L l r v hlr,
    visibleStartSet_selection_eq T Outer A A' u B Λ η L v hv hv']

theorem visible_pair_integral_mono (T : ScheduleTree) (Outer A A' : Finset (List Bool))
    (u B Λ η L C cstar l r : ℝ) (hlr : l ≤ r) (hsub : A ⊆ A') :
    (∫ y in l..r,Real.exp (Silver.nu*y)*adjacentPositiveScore
      (VisibleTilePair T Outer A u B Λ η L y) (pairScore T u Λ C cstar) (cutBlocks T (B+Real.exp y))) ≤
    (∫ y in l..r,Real.exp (Silver.nu*y)*adjacentPositiveScore
      (VisibleTilePair T Outer A' u B Λ η L y) (pairScore T u Λ C cstar) (cutBlocks T (B+Real.exp y))) := by
  apply intervalIntegral.integral_mono_on hlr
    (visible_pair_score_integrable T Outer A u B Λ η L C cstar l r)
    (visible_pair_score_integrable T Outer A' u B Λ η L C cstar l r)
  intro y hy
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply adjacentPositiveScore_keep_mono
  intro I J h
  exact h.mono hsub

end
end SilverAudit.Tiles
