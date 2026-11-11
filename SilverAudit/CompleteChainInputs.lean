-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TileTerminalBeta

namespace SilverAudit.Tiles
open Bands Silver SignedIntervals
noncomputable section
set_option maxHeartbeats 6000000

/-- All local high-lemma inputs reduce to a single exterior height ratio
and one original-subtree negative-mass budget. The interior beta bounds,
all group scales and all chronological successor conditions are proved. -/
theorem complete_chain_inputs (ε ζ cneg : ℝ) (hε : 0<ε) (hζ : 0<ζ) (hcneg : 0<cneg) :
    ∃ δ : ℝ,0<δ ∧ δ ≤ 1/2 ∧
    ∀ (T : ScheduleTree) (v : List Bool) (d : ℕ) (h H B Λ η : ℝ),
      2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → v.all id=false → 0<H →
      (∀ a : List Bool,a.length ≤ d+2 → T.IsGood (v++a) B Λ η) →
      (∀ a : List Bool,a.length ≤ d+2 → B/(T.vertexValue (v++a)-B) ≤ η) →
      let Ke := h-1-drawdown (T.descend v).schedule
      0<Ke → phaseReference*(1+ζ)*(H/Ke) ≤ HighParameters.rq+ε →
      negativeMass (T.descend v).schedule/T.intervalMass v ≤
        cneg*(min ((rho⁻¹/2)^d/8) ((phaseReference/2)*(H/Ke)))*(rho⁻¹/2)^(d+2) →
      ChainInputs T B Λ η ε cneg H (completeGroups T v d h) := by
  obtain ⟨δi,hδi,hδih,hinterior⟩ := interior_beta_bounds ε hε
  obtain ⟨δt,hδt,hδth,hterminal⟩ := actual_terminal_beta_bounds ζ hζ
  obtain ⟨δm,hδm,hδmh,hmass⟩ := actual_group_mass_budget
  let δ := min δi (min δt δm)
  refine ⟨δ,lt_min hδi (lt_min hδt hδm),(min_le_left _ _).trans hδih,?_⟩
  intro T v d h H B Λ η hB hΛ hη hηδ hv hH hgood hpad
  dsimp only
  intro hKe hlast hbudget
  let Ke := h-1-drawdown (T.descend v).schedule
  let lower := min ((rho⁻¹/2)^d/8) ((phaseReference/2)*(H/Ke))
  have hηi := hηδ.trans (min_le_left _ _)
  have hηt := hηδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηm := hηδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hη1 : η<1 := by linarith [hηi.trans hδih]
  have hA : 0<rho⁻¹/2 := div_pos (inv_pos.mpr rho_positive) (by norm_num)
  have hLower : 0 ≤ lower := (lt_min (div_pos (pow_pos hA _) (by norm_num))
    (mul_pos (div_pos shape_reference_positive.1 (by norm_num)) (div_pos hH hKe))).le
  have hmassg := hmass T v d h B Λ η hB hΛ hη hηm hv hgood hpad
  have hgeom := completeGroups_local_geometry T v d h B Λ η hv hgood hpad
  have hnegative (g : TileGroup) (hg : g ∈ completeGroups T v d h) (beta : ℝ) (hb : lower ≤ beta) :
      negativeMass (T.descend g.root).schedule/clockMass T g.root 3 ≤ cneg*beta := by
    have hm := hmassg g hg
    exact negative_budget_transfer _ _ _ _ beta lower ((rho⁻¹/2)^(d+2)) cneg
      (Shallow.intervalMass_positive T v) (pow_pos hA _) hcneg.le hLower hm.1 hm.2 hb hbudget
  apply chainInputs_of_chain
  · apply (completeGroups_neighbors T v d h).imp_of_mem_imp
    intro g next hg hn hneighbor
    obtain ⟨hvg,hggood,hgpad⟩ := hgeom g hg
    obtain ⟨hvn,hngood,hnpad⟩ := hgeom next hn
    obtain ⟨p,hplen,hKeEq⟩ := Neighbor.exterior T v d B Λ η hB hΛ hη1 hgood g next hneighbor
    have hKeG : 0<groupKe T g := by
      rw [hKeEq]
      exact (T.record_virtual_split (v++p) B Λ η hB hΛ hη1 (hgood p (by omega))).1
    have hb := hinterior T v d B Λ η hB hΛ hη hηi hv hgood hpad g next hneighbor
    refine ⟨hvg,hggood,hgpad,hKeG,tileSourceHeight_positive T next.root B Λ η hB hΛ hη1 hngood,hb.2,?_⟩
    exact hnegative g hg _ ((min_le_left _ _).trans hb.1)
  · intro g hg
    have hmem := List.mem_of_mem_getLast? hg
    obtain ⟨hvg,hggood,hgpad⟩ := hgeom g hmem
    have hKeEq := complete_last_exterior T v d h B Λ η hB hΛ hη1 hgood g hg
    have hKeG : 0<groupKe T g := by rw [hKeEq]; exact hKe
    have hb := hterminal T g.root B Λ η hB hΛ hη hηt hvg hggood hgpad (groupKe T g) H hKeG hH
    rw [hKeEq] at hb
    refine ⟨hvg,hggood,hgpad,hKeG,hH,?_,?_⟩
    · rw [hKeEq]
      exact hb.2.trans hlast
    · apply hnegative g hmem
      rw [hKeEq]
      exact (min_le_right _ _).trans hb.1

end
end SilverAudit.Tiles
