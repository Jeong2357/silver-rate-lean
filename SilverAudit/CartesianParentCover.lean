-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CartesianRemainderWeight

namespace SilverAudit.Bands
open Set
noncomputable section
set_option maxHeartbeats 3000000

def ScheduleTree.goodParentVertices (T : ScheduleTree) (S : Finset (List Bool)) (B Λ η : ℝ) : Finset (List Bool) := by
  classical
  exact S.filter (fun v => T.IsGood v B Λ η ∧ ∃ p : List Bool,∃ b : Bool,v=p++[b] ∧ T.IsGood p B Λ η)

theorem exists_parent_path (v : List Bool) (hv : v ≠ []) : ∃ p : List Bool,∃ b : Bool,v=p++[b] := by
  have hr : v.reverse ≠ [] := by simpa using hv
  obtain ⟨b,p,heq⟩ := List.exists_cons_of_ne_nil hr
  have hh := congrArg List.reverse heq
  simp only [List.reverse_reverse,List.reverse_cons] at hh
  exact ⟨p.reverse,b,hh⟩

/-- The actual exceptional-parent partition used by the absolute-gain proof.
Parents outside the enlarged band charge an actual upper-cut frontier root. -/
theorem cartesian_band_parent_cover (T : ScheduleTree) (hT : T.Cartesian) (l r L H B Λ η : ℝ)
    (hLl : L ≤ l) (hrH : r ≤ H) :
    ∀ v ∈ T.vertexLogBand l r\T.goodParentVertices (T.vertexLogBand l r) B Λ η,
      v ∈ T.badVertices (T.vertexLogBand l r) B Λ η ∨
      v ∈ T.frontierPaths (Real.exp H) ∨
      ∃ p ∈ T.badVertices (T.vertexLogBand L H) B Λ η,∃ b : Bool,v=p++[b] := by
  classical
  intro v hv
  obtain ⟨hS,hnot⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨hvnode,hlogv⟩ := Finset.mem_filter.mp hS
  by_cases hvgood : T.IsGood v B Λ η
  · have hvpos := (T.vertexValue_positive_iff hT v).mpr hvnode
    have hvH : T.vertexValue v ≤ Real.exp H :=
      (Real.log_le_iff_le_exp hvpos).mp (hlogv.2.trans hrH)
    by_cases hv0 : v=[]
    · subst v
      exact Or.inr (Or.inl (T.frontier_root_mem (Real.exp H) hvH))
    · obtain ⟨p,b,rfl⟩ := exists_parent_path v hv0
      have hp := T.parent_priority hT p b hvnode
      by_cases hpgood : T.IsGood p B Λ η
      · exact False.elim (hnot (Finset.mem_filter.mpr ⟨hS,hvgood,p,b,rfl,hpgood⟩))
      · by_cases hpBand : p ∈ T.vertexLogBand L H
        · exact Or.inr (Or.inr ⟨p,Finset.mem_filter.mpr ⟨hpBand,hpgood⟩,b,rfl⟩)
        · have hppos := (T.vertexValue_positive_iff hT p).mpr hp.1
          have hlogmono := Real.log_le_log hvpos hp.2
          have hpLower : L ≤ Real.log (T.vertexValue p) := hLl.trans (hlogv.1.trans hlogmono)
          have hpH : H < Real.log (T.vertexValue p) := by
            apply lt_of_not_ge
            intro hh
            exact hpBand (Finset.mem_filter.mpr ⟨hp.1,hpLower,hh⟩)
          have hparentH : Real.exp H<T.vertexValue p := (Real.lt_log_iff_exp_lt hppos).mp hpH
          exact Or.inr (Or.inl (T.frontier_child_mem hT (Real.exp H) p b hvnode hparentH hvH))
  · exact Or.inl (Finset.mem_filter.mpr ⟨hS,hvgood⟩)

end
end SilverAudit.Bands
