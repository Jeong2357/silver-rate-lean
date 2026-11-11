-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighSourceQueries
import SilverAudit.ActualSuffixPreservation

namespace SilverAudit.HighInterpolation
open HighParameters HighNeighborhood GramRealization SignedPhase Trajectory
noncomputable section
set_option maxHeartbeats 4600000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem Witness.actual_preserves_suffix {θ : Param} {ξ : Coordinates} {n : ℕ} {D : Data E n}
    {a₂ : ℝ} {gaps : Fin 8 → List ℝ} {steps : Fin 8 → ℝ}
    (W : Witness θ ξ n D a₂ gaps steps) :
    let h := phaseSchedule gaps steps++List.ofFn D.steps
    PreservesSuffix (actualData h.length (fun i => h[i.val]) (Moreau.planeEpigraph W.rows W.offsets) W.source) D := by
  dsimp only
  let U : E →ₗᵢ[ℝ] Extended E := {
    toLinearMap := oldEmbedding (F := EuclideanSpace ℝ (Fin 8))
    norm_map' := oldEmbedding_norm
  }
  exact actualData_preserves_suffix D (phaseSchedule gaps steps) (Moreau.planeEpigraph W.rows W.offsets) W.source U
    W.suffix_trace (fun i => (W.suffix_values i).2.1) (fun i => (W.suffix_values i).2.2)

/-- The physical witness supplies an actual complete trajectory that can
be used as the retained suffix of another high or shallow construction. -/
theorem Witness.full_source_data {θ : Param} {ξ : Coordinates} {n : ℕ} {D : Data E n}
    {a₂ : ℝ} {gaps : Fin 8 → List ℝ} {steps : Fin 8 → ℝ}
    (W : Witness θ ξ n D a₂ gaps steps) (hμ : 0<θ 15) (hH : 0<H1 θ) :
    let h := phaseSchedule gaps steps++List.ofFn D.steps
    ∃ R : Data (Extended E) h.length,List.ofFn R.steps=h ∧ R.x 0=W.source ∧ R.x 0 ≠ 0 ∧
      SourceBounds R (H1 θ/θ 15) ∧
      R.d (Fin.last h.length)+‖R.g (Fin.last h.length)‖^2/2=
        D.d (Fin.last n)+‖D.g (Fin.last n)‖^2/2 ∧ PreservesSuffix R D := by
  dsimp only
  let h := phaseSchedule gaps steps++List.ofFn D.steps
  let S := Moreau.planeEpigraph W.rows W.offsets
  let steps' : Fin h.length → ℝ := fun i => h[i.val]
  let R := actualData h.length steps' S W.source
  have hsteps : List.ofFn R.steps=h := List.ofFn_getElem
  have hsource : R.x 0=W.source := orbit_zero h.length steps' (Moreau.gradient S) W.source
  have hbounds : SourceBounds R (H1 θ/θ 15) :=
    Shallow.source_bounds_of_prefix_interfaces W.rows W.offsets W.source (H1 θ/θ 15) h
      (W.all_prefix_interfaces hμ hH)
  refine ⟨R,hsteps,hsource,by rw [hsource]; exact W.nonzero,hbounds,?_,W.actual_preserves_suffix⟩
  have ht := W.suffix_trace (Fin.last n)
  rw [Fin.val_last,List.take_of_length_le (by simp)] at ht
  have hlast : R.x (Fin.last h.length)=embedOld (D.x (Fin.last n)) := by
    change orbit h.length steps' (Moreau.gradient S) W.source (Fin.last h.length)=_
    rw [orbit_last]
    have hs : List.ofFn steps'=h := List.ofFn_getElem
    rw [hs]
    exact ht
  have he : R.d (Fin.last h.length)+‖R.g (Fin.last h.length)‖^2/2=
      Moreau.envelope S (R.x (Fin.last h.length)) := rfl
  rw [he,hlast]
  exact (W.suffix_values (Fin.last n)).2.2

end
end SilverAudit.HighInterpolation
