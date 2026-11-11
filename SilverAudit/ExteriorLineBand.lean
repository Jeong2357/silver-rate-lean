-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ExteriorLine

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 3600000

theorem exteriorLine_vertex (T : ScheduleTree) (p : List Bool) (i N : ℕ)
    (hi : i ≤ N) (hN : exteriorLine p N ∈ T.vertexPaths) : exteriorLine p i ∈ T.vertexPaths := by
  obtain ⟨d,hd⟩ := exteriorLine_prefix p i N hi
  exact T.vertexPaths_prefix _ d (by rwa [hd])

theorem exteriorLine_value_antitone (T : ScheduleTree) (hT : T.Cartesian) (p : List Bool) (i j N : ℕ)
    (hij : i ≤ j) (hjN : j ≤ N) (hN : exteriorLine p N ∈ T.vertexPaths) :
    T.vertexValue (exteriorLine p j) ≤ T.vertexValue (exteriorLine p i) := by
  have hj := exteriorLine_vertex T p j N hjN hN
  obtain ⟨d,hd⟩ := exteriorLine_prefix p i j hij
  have hh := T.ancestor_value_le hT (exteriorLine p i) d (by rwa [hd])
  simpa only [hd] using hh

/-- An exterior line can enter a logarithmic band only once before its
given in-band endpoint; all subsequent ancestors on the line stay inside. -/
theorem exteriorLine_band_suffix (T : ScheduleTree) (hT : T.Cartesian) (p : List Bool) (N : ℕ) (B l r : ℝ)
    (hN : exteriorLine p N ∈ T.effectiveVertexBand B l r) :
    ∀ i j : ℕ,i ≤ j → j ≤ N → exteriorLine p i ∈ T.effectiveVertexBand B l r →
      exteriorLine p j ∈ T.effectiveVertexBand B l r := by
  intro i j hij hjN hi
  obtain ⟨hNpath,hNB,hNlog⟩ := Finset.mem_filter.mp hN
  obtain ⟨hipath,hiB,hilog⟩ := Finset.mem_filter.mp hi
  have hjpath := exteriorLine_vertex T p j N hjN hNpath
  have hvalN := exteriorLine_value_antitone T hT p j N N hjN le_rfl hNpath
  have hvalI := exteriorLine_value_antitone T hT p i j N hij hjN hNpath
  have hjB : B<T.vertexValue (exteriorLine p j) := hNB.trans_le hvalN
  have hlo := Real.log_le_log (sub_pos.mpr hNB) (sub_le_sub_right hvalN B)
  have hhi := Real.log_le_log (sub_pos.mpr hjB) (sub_le_sub_right hvalI B)
  exact Finset.mem_filter.mpr ⟨hjpath,hjB,hNlog.1.trans hlo,hhi.trans hilog.2⟩

/-- The first in-band interval on an exterior line starting above the band
is exactly a root of the actual upper threshold pruning. -/
theorem exteriorLine_first_frontier (T : ScheduleTree) (hT : T.Cartesian) (p : List Bool) (s N : ℕ) (B l r : ℝ)
    (hsN : s ≤ N) (hN : exteriorLine p N ∈ T.effectiveVertexBand B l r)
    (hzero : exteriorLine p 0 ∉ T.effectiveVertexBand B l r)
    (hs : exteriorLine p s ∈ T.effectiveVertexBand B l r)
    (hfirst : ∀ i : ℕ,i<s → exteriorLine p i ∉ T.effectiveVertexBand B l r) :
    exteriorLine p s ∈ T.frontierPaths (B+Real.exp r) := by
  have hs0 : 0 < s := by
    by_contra hn
    have heq : s=0 := by omega
    exact hzero (heq ▸ hs)
  have hs1 : s-1+1=s := Nat.sub_add_cancel hs0
  obtain ⟨b,hchild⟩ := exteriorLine_succ_child p (s-1)
  rw [hs1] at hchild
  obtain ⟨hNpath,hNB,hNlog⟩ := Finset.mem_filter.mp hN
  obtain ⟨hspath,hsB,hslog⟩ := Finset.mem_filter.mp hs
  have hprevpath := exteriorLine_vertex T p (s-1) N (by omega) hNpath
  have hpriority := exteriorLine_value_antitone T hT p (s-1) s N (by omega) hsN hNpath
  have hpB : B<T.vertexValue (exteriorLine p (s-1)) := hsB.trans_le hpriority
  have hplow : l ≤ Real.log (T.vertexValue (exteriorLine p (s-1))-B) :=
    hslog.1.trans (Real.log_le_log (sub_pos.mpr hsB) (sub_le_sub_right hpriority B))
  have hprevnot := hfirst (s-1) (by omega)
  have hphi : r<Real.log (T.vertexValue (exteriorLine p (s-1))-B) := by
    by_contra hn
    exact hprevnot (Finset.mem_filter.mpr ⟨hprevpath,hpB,hplow,le_of_not_gt hn⟩)
  have hpθ : B+Real.exp r<T.vertexValue (exteriorLine p (s-1)) := by
    have hh := (Real.lt_log_iff_exp_lt (sub_pos.mpr hpB)).mp hphi
    linarith
  have hvθ : T.vertexValue (exteriorLine p s) ≤ B+Real.exp r := by
    have hh := (Real.log_le_iff_le_exp (sub_pos.mpr hsB)).mp hslog.2
    linarith
  have hh := T.frontier_child_mem hT (B+Real.exp r) (exteriorLine p (s-1)) b
    (by rw [← hchild]; exact hspath) hpθ (by rwa [← hchild])
  rwa [← hchild] at hh

end
end SilverAudit.Bands
