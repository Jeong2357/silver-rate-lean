-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.SourceInterfaceConcatenation

namespace SilverAudit.Shallow
open Silver Bands SignedIntervals SignedPhase
noncomputable section
set_option maxHeartbeats 4600000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- One actual complete finite trajectory carries every source bound,
preserves the original signed chronological schedule, and has exactly
the retained suffix's final value. -/
theorem ActualSetup.full_source_data {n : ℕ} {Q : Trajectory.Data E n} {T : ScheduleTree} {p : List Bool}
    {F Z C e : ℝ} (A : ActualSetup Q T p F Z C e) (B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1) (hL : T.IsGood (p++[false]) B Λ η) :
    let h := ((T.descend (p++[false])).schedule++[T.vertexValue p])++List.ofFn Q.steps
    ∃ R : Trajectory.Data (Extended E) h.length,List.ofFn R.steps=h ∧
      R.x 0=freshSource A.sourceNorm ∧ ‖R.x 0‖^2=A.sourceNorm ∧ R.x 0 ≠ 0 ∧
      Trajectory.SourceBounds R A.setup.H ∧
      R.d (Fin.last h.length)+‖R.g (Fin.last h.length)‖^2/2=Q.d (Fin.last n)+‖Q.g (Fin.last n)‖^2/2 := by
  dsimp only
  let U := (T.descend ((p++[false])++[false])).schedule
  let V := (T.descend ((p++[false])++[true])).schedule
  let h := ((T.descend (p++[false])).schedule++[T.vertexValue p])++List.ofFn Q.steps
  let S := Moreau.planeEpigraph A.setup.rows A.setup.rows_nonnegative
  let X : Extended E := freshSource A.sourceNorm
  let steps : Fin h.length → ℝ := fun i => h[i.val]
  let R := Trajectory.actualData h.length steps S X
  have hRsteps : List.ofFn R.steps=h := List.ofFn_getElem
  have hR0 : R.x 0=X := Trajectory.orbit_zero h.length steps (Moreau.gradient S) X
  have hRnorm : ‖R.x 0‖^2=A.sourceNorm := by rw [hR0]; exact freshSource_norm_sq A.sourceNorm A.sourceNorm_positive.le
  have hRne : R.x 0 ≠ 0 := by rw [hR0]; exact freshSource_nonzero A.sourceNorm A.sourceNorm_positive
  have hL0 : 0<T.vertexValue (p++[false]) := by linarith [hL.1]
  have hsplit := T.schedule_split (p++[false]) hL0
  have hUmax : 1+prefixMax U=A.setup.t := by rw [A.t_eq]; rfl
  have hVmax : 1+prefixMax V=A.setup.u := by rw [A.u_eq]; rfl
  have hneg : negativeMass U ≤ A.setup.ε := by
    rw [A.epsilon_eq,hsplit,SignedPhase.negativeMass_append,SignedPhase.negativeMass_append]
    have h1 := SignedPhase.negativeMass_nonnegative [T.vertexValue (p++[false])]
    have h2 := SignedPhase.negativeMass_nonnegative V
    change negativeMass U ≤ negativeMass U+negativeMass [T.vertexValue (p++[false])]+negativeMass V
    linarith only [h1,h2]
  have hsums := shallow_phase_sums T p B Λ η hB hΛ hη hL
  have hsumU : U.sum+T.vertexValue (p++[false])=A.setup.H := by rw [A.H_eq]; exact hsums.1
  have hsumV : V.sum+T.vertexValue p=A.setup.u+A.setup.ell := by rw [A.u_eq,A.ell_eq]; exact hsums.2
  have hschedule : ((U++[T.vertexValue (p++[false])])++(V++[T.vertexValue p]))=
      (T.descend (p++[false])).schedule++[T.vertexValue p] := by rw [hsplit]; simp only [U,V,List.append_assoc]
  have hprefix := A.setup.all_prefix_interfaces U V (T.vertexValue (p++[false])) (T.vertexValue p)
    hUmax hVmax hneg hsumU hsumV rfl
  change ∀ p' : List ℝ,p'.IsPrefix (((U++[T.vertexValue (p++[false])])++(V++[T.vertexValue p]))++List.ofFn Q.steps) →
    QueryInterface A.setup.rows A.setup.rows_nonnegative X A.setup.H (run p' (Moreau.gradient S) X) at hprefix
  rw [hschedule] at hprefix
  have hbounds : Trajectory.SourceBounds R A.setup.H :=
    source_bounds_of_prefix_interfaces A.setup.rows A.setup.rows_nonnegative X A.setup.H h hprefix
  refine ⟨R,hRsteps,hR0,hRnorm,hRne,hbounds,?_⟩
  obtain ⟨hX,hconv,hgrad,hlip,hzero,hpos,hsuffix⟩ := A.realizes_suffix B Λ η hB hΛ hη hL
  obtain ⟨htrace,hg,hvalue,hi⟩ := hsuffix (Fin.last n)
  rw [Fin.val_last,List.take_of_length_le (by simp)] at htrace
  have hlast : R.x (Fin.last h.length)=embedding (Q.x (Fin.last n)) := by
    change Trajectory.orbit h.length steps (Moreau.gradient S) X (Fin.last h.length)=_
    rw [Trajectory.orbit_last]
    have hs : List.ofFn steps=h := List.ofFn_getElem
    rw [hs]
    exact htrace
  have henergy : R.d (Fin.last h.length)+‖R.g (Fin.last h.length)‖^2/2=Moreau.envelope S (R.x (Fin.last h.length)) := rfl
  rw [henergy,hlast]
  exact hvalue

end
end SilverAudit.Shallow
