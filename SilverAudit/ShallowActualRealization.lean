-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ShallowRightArcs

namespace SilverAudit.Shallow
open Set Silver Bands SignedIntervals SignedPhase
noncomputable section
set_option maxHeartbeats 4600000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual original left subtree and root pivot reach the isometric
copy of the frozen suffix source. Every retained suffix query, value,
gradient, and source interface is realized by one explicit smooth function. -/
theorem ActualSetup.realizes_suffix {n : ℕ} {Q : Trajectory.Data E n} {T : ScheduleTree} {p : List Bool}
    {F Z C e : ℝ} (A : ActualSetup Q T p F Z C e) (B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1) (hL : T.IsGood (p++[false]) B Λ η) :
    let S := Moreau.planeEpigraph A.setup.rows A.setup.rows_nonnegative
    freshSource (E:=E) A.sourceNorm ≠ 0 ∧ ConvexOn ℝ univ (Moreau.envelope S) ∧
      (∀ x,HasGradientAt (Moreau.envelope S) (Moreau.gradient S x) x) ∧
      (∀ x y,‖Moreau.gradient S x-Moreau.gradient S y‖ ≤ ‖x-y‖) ∧
      Moreau.envelope S 0=0 ∧ (∀ x,0 ≤ Moreau.envelope S x) ∧
      ∀ i : Fin (n+1),
        run (((T.descend (p++[false])).schedule++[T.vertexValue p])++(List.ofFn Q.steps).take i.val)
          (Moreau.gradient S) (freshSource A.sourceNorm)=embedding (Q.x i) ∧
        Moreau.gradient S (embedding (Q.x i))=embedding (Q.g i) ∧
        Moreau.envelope S (embedding (Q.x i))=Q.d i+‖Q.g i‖^2/2 ∧
        SourceInterface A.setup.rows (freshSource A.sourceNorm) A.setup.H (embedding (Q.z i)) (embedding (Q.g i)) := by
  dsimp only
  let U := (T.descend ((p++[false])++[false])).schedule
  let V := (T.descend ((p++[false])++[true])).schedule
  let Q' := Q.isometry (embedding (E:=E))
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
      (T.descend (p++[false])).schedule++[T.vertexValue p] := by
    rw [hsplit]
    simp only [U,V,List.append_assoc]
  obtain ⟨hconv,hgrad,hlip,hzero,hpos,hrunU,hrunUV,hsuffix⟩ :=
    finite_realization Q' (freshSource A.sourceNorm) (embedding (Q.x 0)) A.setup U V
      (T.vertexValue (p++[false])) (T.vertexValue p) hUmax hVmax hneg hsumU hsumV rfl
  refine ⟨freshSource_nonzero A.sourceNorm A.sourceNorm_positive,hconv,hgrad,hlip,hzero,hpos,fun i => ?_⟩
  obtain ⟨htrace,hg,hvalue⟩ := hsuffix i
  change run (((U++[T.vertexValue (p++[false])])++(V++[T.vertexValue p]))++(List.ofFn Q.steps).take i.val) _ _=
    embedding (Q.x i) at htrace
  rw [hschedule] at htrace
  have hv : Moreau.envelope (Moreau.planeEpigraph A.setup.rows A.setup.rows_nonnegative) (embedding (Q.x i))=
      Q.d i+‖Q.g i‖^2/2 := by
    change Moreau.envelope _ (embedding (Q.x i))=Q.d i+‖embedding (Q.g i)‖^2/2 at hvalue
    simpa only [(embedding (E:=E)).norm_map] using hvalue
  exact ⟨htrace,hg,hv,A.setup.suffix_interface i⟩

end
end SilverAudit.Shallow
