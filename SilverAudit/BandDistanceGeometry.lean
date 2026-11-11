-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CollarBoundarySets

namespace SilverAudit.Transport
open Bands SimpleGraph
open scoped Classical
noncomputable section
set_option maxHeartbeats 7500000

theorem bandDistance_parent_edge (T : ScheduleTree) (V Bad : Finset (List Bool)) (B : ℝ)
    (hroots : forestRoots V ⊆ Bad) (v : List Bool) (hv : v ∈ V) (hne : v ≠ []) (hp : v.dropLast ∈ V) :
    |bandDistance T V Bad B v-bandDistance T V Bad B v.dropLast| ≤
      |Real.log (T.vertexValue v-B)-Real.log (T.vertexValue v.dropLast-B)| := by
  have h := bandForestDistance_edge T V Bad B hroots
    (v := ⟨v,hv⟩) (p := ⟨v.dropLast,hp⟩) (Or.inl ⟨hne,rfl⟩)
  simpa only [bandDistance,dif_pos hv,dif_pos hp] using h

/-- A regular boundary vertex and its parent enter successive collars.
The statement uses the literal shortest weighted forest distance. -/
theorem regular_collar_parent_enters : ∃ δ ell : ℝ,0<δ ∧ Real.log Silver.rho<ell ∧
    ∀ (T : ScheduleTree) (V Bad : Finset (List Bool)) (B Λ η τ : ℝ),
    2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → 0 ≤ τ → forestRoots V ⊆ Bad →
    (∀ v ∈ V\Bad,T.IsGood v B Λ η) →
    ∀ v ∈ regularCollarRoots V Bad (collarSet V (bandDistance T V Bad B) τ),
      v.dropLast ∈ collarSet V (bandDistance T V Bad B) (τ+ell) := by
  obtain ⟨δ,hδ,hconstants⟩ := good_forest_edge_constants
  let ell := 2*Real.log Silver.rho+1
  refine ⟨δ,ell,hδ,by dsimp only [ell]; linarith [Silver.log_rho_positive],?_⟩
  intro T V Bad B Λ η τ hB hΛ hη hηδ hτ hroots hgood v hv
  let distance := bandDistance T V Bad B
  let U := collarSet V distance τ
  obtain ⟨hvU,hvBad,hvne,hpV,hpU⟩ := regularCollarRoots_parent V Bad U (collarSet_subset _ _ _) v hv
  have hvV := (Finset.mem_filter.mp hvU).1
  have hvτ := (Finset.mem_filter.mp hvU).2
  have hpBad : v.dropLast ∉ Bad := by
    intro hh
    have hpdist := bandDistance_bad T V Bad B v.dropLast hh
    exact hpU (Finset.mem_filter.mpr ⟨hpV,by change bandDistance T V Bad B v.dropLast ≤ τ; rw [hpdist]; exact hτ⟩)
  let b := v.getLast hvne
  have heq : v.dropLast++[b]=v := List.dropLast_append_getLast hvne
  have hg := hconstants T v.dropLast b B Λ η hB hΛ hη hηδ
    (hgood _ (Finset.mem_sdiff.mpr ⟨hpV,hpBad⟩))
    (by rw [heq]; exact hgood _ (Finset.mem_sdiff.mpr ⟨hvV,hvBad⟩))
  rw [heq] at hg
  have hedge : |Real.log (T.vertexValue v-B)-Real.log (T.vertexValue v.dropLast-B)|<ell := by
    rw [abs_sub_comm,abs_of_nonneg (by linarith only [hg.1,Silver.log_rho_positive])]
    dsimp only [ell]
    linarith only [hg.2.1]
  have hdist := (abs_le.mp (bandDistance_parent_edge T V Bad B hroots v hvV hvne hpV)).1
  exact Finset.mem_filter.mpr ⟨hpV,by change bandDistance T V Bad B v.dropLast ≤ τ+ell; linarith only [hdist,hedge,hvτ]⟩

/-- Bad vertices cannot be new non-band collar roots once the radius exceeds
every edge whose parent is outside the exceptional set. -/
theorem bad_collar_root_is_band_root (T : ScheduleTree) (V Bad : Finset (List Bool)) (B τ L : ℝ)
    (hroots : forestRoots V ⊆ Bad) (hLτ : L ≤ τ)
    (hedge : ∀ v ∈ V,v ≠ [] → v.dropLast ∈ V → v.dropLast ∉ Bad →
      |Real.log (T.vertexValue v-B)-Real.log (T.vertexValue v.dropLast-B)| ≤ L)
    (v : List Bool) (hv : v ∈ forestRoots (collarSet V (bandDistance T V Bad B) τ)) (hvBad : v ∈ Bad) :
    v ∈ forestRoots V := by
  classical
  let U := collarSet V (bandDistance T V Bad B) τ
  obtain ⟨hvU,hroot⟩ := Finset.mem_filter.mp hv
  have hvV := (Finset.mem_filter.mp hvU).1
  by_contra hnot
  have hvne : v ≠ [] := fun h => hnot (Finset.mem_filter.mpr ⟨hvV,Or.inl h⟩)
  have hpV : v.dropLast ∈ V := by
    by_contra h
    exact hnot (Finset.mem_filter.mpr ⟨hvV,Or.inr h⟩)
  have hpU : v.dropLast ∉ U := hroot.resolve_left hvne
  have hτ : 0 ≤ τ := (bandDistance_nonneg T V Bad B v).trans (Finset.mem_filter.mp hvU).2
  have hpBad : v.dropLast ∉ Bad := by
    intro h
    exact hpU (Finset.mem_filter.mpr ⟨hpV,by rw [bandDistance_bad T V Bad B _ h]; exact hτ⟩)
  have hdist := (abs_le.mp (bandDistance_parent_edge T V Bad B hroots v hvV hvne hpV)).1
  rw [bandDistance_bad T V Bad B v hvBad] at hdist
  have hel := hedge v hvV hvne hpV hpBad
  exact hpU (Finset.mem_filter.mpr ⟨hpV,by linarith only [hdist,hel,hLτ]⟩)

end
end SilverAudit.Transport
