-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TileGroupMassBudget

namespace SilverAudit.Tiles
open Bands Silver SignedIntervals
noncomputable section
set_option maxHeartbeats 5400000

theorem actual_terminal_beta_bounds (ζ : ℝ) (hζ : 0<ζ) : ∃ δ : ℝ,0<δ ∧ δ ≤ 1/2 ∧
    ∀ (T : ScheduleTree) (v : List Bool) (B Λ η : ℝ),
      2 ≤ B → 0 ≤ Λ → 0 ≤ η → η ≤ δ → v.all id=false →
      (∀ a : List Bool,a.length ≤ 2 → T.IsGood (v++a) B Λ η) →
      (∀ a : List Bool,a.length ≤ 2 → B/(T.vertexValue (v++a)-B) ≤ η) →
      ∀ (Ke H : ℝ),0<Ke → 0<H →
        (phaseReference/2)*(H/Ke) ≤ tileBeta T v Ke H ∧
        tileBeta T v Ke H ≤ (phaseReference*(1+ζ))*(H/Ke) := by
  obtain ⟨δ,hδ,hδhalf,hshape⟩ := actual_shape_bounds ζ hζ
  refine ⟨δ,hδ,hδhalf,?_⟩
  intro T v B Λ η hB hΛ hη hηδ hv hgood hpad Ke H hKe hH
  have hh := hshape T v B Λ η hB hΛ hη hηδ hv hgood hpad
  have hl := mul_le_mul_of_nonneg_right hh.1 (div_pos hH hKe).le
  have hu := mul_le_mul_of_nonneg_right hh.2.1 (div_pos hH hKe).le
  rw [tileBeta_phase]
  simpa only [mul_div_assoc] using And.intro hl hu

theorem complete_last_exterior (T : ScheduleTree) (v : List Bool) (d : ℕ) (h B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1)
    (hgood : ∀ a : List Bool,a.length ≤ d+2 → T.IsGood (v++a) B Λ η)
    (g : TileGroup) (hg : g ∈ (completeGroups T v d h).getLast?) :
    groupKe T g=h-1-drawdown (T.descend v).schedule := by
  rw [completeGroups_last] at hg
  have heq : (⟨v++List.replicate d true,h⟩ : TileGroup)=g := by simpa using hg
  subst g
  have hline : ∀ i : ℕ,i<d → T.IsGood (v++List.replicate i true) B Λ η := by
    intro i hi
    exact hgood _ (by simp only [List.length_replicate]; omega)
  have hd := T.good_right_drawdown v d B Λ η hB hΛ hη hline
  change h-1-drawdown (T.descend (v++List.replicate d true)).schedule=h-1-drawdown (T.descend v).schedule
  rw [← hd]

end
end SilverAudit.Tiles
