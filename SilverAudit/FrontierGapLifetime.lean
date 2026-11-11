-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.BandExposedTileScore

namespace SilverAudit.Tiles
open Bands Set
noncomputable section
set_option maxHeartbeats 6500000

/-- Every nonroot actual cut interval has an actual selected parent,
including intervals that are leaves without a positive pivot. -/
theorem frontier_parent_above (T : ScheduleTree) (θ : ℝ) (v : List Bool)
    (hv : v ∈ T.frontierPaths θ) (hne : v ≠ []) :
    v.dropLast ∈ T.vertexPaths ∧ θ<T.vertexValue v.dropLast := by
  induction T generalizing v with
  | leaf xs =>
    have heq : v=[] := Finset.mem_singleton.mp hv
    exact False.elim (hne heq)
  | node left q right ihL ihR =>
    by_cases hq : θ<q
    · rw [ScheduleTree.frontierPaths,if_pos hq] at hv
      rcases Finset.mem_union.mp hv with hv | hv
      · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
        cases a with
        | nil => exact ⟨ScheduleTree.root_mem _ _ _,hq⟩
        | cons b a =>
          obtain ⟨hp,hpθ⟩ := ihL (b::a) ha (by simp)
          exact ⟨(ScheduleTree.left_path_mem left right q _).mpr hp,hpθ⟩
      · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
        cases a with
        | nil => exact ⟨ScheduleTree.root_mem _ _ _,hq⟩
        | cons b a =>
          obtain ⟨hp,hpθ⟩ := ihR (b::a) ha (by simp)
          exact ⟨(ScheduleTree.right_path_mem left right q _).mpr hp,hpθ⟩
    · rw [ScheduleTree.frontierPaths,if_neg hq] at hv
      exact False.elim (hne (Finset.mem_singleton.mp hv))

/-- At a lower cut, every interval is either already present at the upper
cut or was created by a literal parent pivot inside the intervening band. -/
theorem frontier_initial_or_band_parent (T : ScheduleTree) (hT : T.Cartesian) (B l r y : ℝ)
    (hB : 0 ≤ B) (hy : y ∈ Icc l r) (v : List Bool) (hv : v ∈ T.frontierPaths (B+Real.exp y)) :
    v ∈ T.frontierPaths (B+Real.exp r) ∨
      (v ≠ [] ∧ v.dropLast ∈ T.effectiveOpenBand B l r) := by
  have hθy : 0 ≤ B+Real.exp y := add_nonneg hB (Real.exp_pos _).le
  have hθr : 0 ≤ B+Real.exp r := add_nonneg hB (Real.exp_pos _).le
  have hvr : T.vertexValue v ≤ B+Real.exp r := by
    linarith only [T.frontier_value_le hT _ hθy v hv,Real.exp_le_exp.mpr hy.2]
  by_cases hne : v=[]
  · subst v
    exact Or.inl (T.frontier_root_mem _ hvr)
  · obtain ⟨hp,hpθ⟩ := frontier_parent_above T _ v hv hne
    by_cases hpr : B+Real.exp r<T.vertexValue v.dropLast
    · have heq : v.dropLast++[v.getLast hne]=v := List.dropLast_append_getLast hne
      have hf := T.frontier_child_of_parent hT _ hθr v.dropLast (v.getLast hne) hpr (by rwa [heq])
      exact Or.inl (by rwa [heq] at hf)
    · have hpB : B<T.vertexValue v.dropLast := by linarith [Real.exp_pos y]
      have hlo : l<Real.log (T.vertexValue v.dropLast-B) := hy.1.trans_lt
        ((Real.lt_log_iff_exp_lt (sub_pos.mpr hpB)).mpr (by linarith only [hpθ]))
      have hhi : Real.log (T.vertexValue v.dropLast-B) ≤ r :=
        (Real.log_le_iff_le_exp (sub_pos.mpr hpB)).mpr (by linarith only [le_of_not_gt hpr])
      exact Or.inr ⟨hne,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp,hpB,hlo.le,hhi⟩,hlo⟩⟩

theorem frontier_gap_before_parent (T : ScheduleTree) (B y : ℝ) (v : List Bool)
    (hv : v ∈ T.frontierPaths (B+Real.exp y)) (hne : v ≠ []) :
    B<T.vertexValue v.dropLast ∧ y<Real.log (T.vertexValue v.dropLast-B) := by
  have hh := (frontier_parent_above T _ v hv hne).2
  have hparent : B<T.vertexValue v.dropLast := by linarith [Real.exp_pos y]
  exact ⟨hparent,(Real.lt_log_iff_exp_lt (sub_pos.mpr hparent)).mpr (by linarith only [hh])⟩

end
end SilverAudit.Tiles
