-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.FrontierRefinementBudget

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 3000000

/-- Every good-parent/good-child shadow interval consists of thresholds at
which the child's actual chronological interval is a frontier gap. -/
theorem good_edge_shadow_frontier : ∃ δ > 0,∀ (T : ScheduleTree) (p : List Bool) (b : Bool) (B Λ η : ℝ),
    T.Cartesian → 2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ →
    T.IsGood p B Λ η → T.IsGood (p++[b]) B Λ η →
    ∀ y ∈ Set.Icc (Real.log (T.vertexValue (p++[b])-B)+Real.log Silver.rho/4)
      (Real.log (T.vertexValue (p++[b])-B)+Real.log Silver.rho/2),
      p++[b] ∈ T.frontierPaths (B+Real.exp y) := by
  obtain ⟨C,hC,d,hd,hbound⟩ := cartesian_good_edges
  have hω : 0 < Real.log Silver.rho := Real.log_pos (by linarith [Silver.rho_bounds.1])
  let δ := min d (Real.log Silver.rho/(4*C))
  have hδ : 0 < δ := lt_min hd (div_pos hω (by positivity))
  refine ⟨δ,hδ,fun T p b B Λ η hT hB hΛ hη hηδ hp hv y hy => ?_⟩
  have hηd : η ≤ d := hηδ.trans (min_le_left _ _)
  have hscale : C*η ≤ Real.log Silver.rho/4 := by
    have hh := hηδ.trans (min_le_right _ _)
    have hprod := (le_div_iff₀ (by positivity : 0 < 4*C)).mp hh
    nlinarith
  have hedge := (hbound T p b B Λ η hB hΛ hη hηd hp hv).2.1
  have hgap := (abs_le.mp hedge).1
  have htP : 0 < T.vertexValue p-B := sub_pos.mpr hp.1
  have htV : 0 < T.vertexValue (p++[b])-B := sub_pos.mpr hv.1
  have hyp : y < Real.log (T.vertexValue p-B) := by linarith [hy.2]
  have hyv : Real.log (T.vertexValue (p++[b])-B) ≤ y := by linarith [hy.1]
  have hparent : B+Real.exp y<T.vertexValue p := by
    have hh := (Real.lt_log_iff_exp_lt htP).mp hyp
    linarith
  have hchild : T.vertexValue (p++[b]) ≤ B+Real.exp y := by
    have hh := (Real.log_le_iff_le_exp htV).mp hyv
    linarith
  have hc : p++[b] ∈ T.vertexPaths := (T.vertexValue_positive_iff hT (p++[b])).mp (by linarith [hv.1])
  exact T.frontier_child_mem hT (B+Real.exp y) p b hc hparent hchild

end
end SilverAudit.Bands
