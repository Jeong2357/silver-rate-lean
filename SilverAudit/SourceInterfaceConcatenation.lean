-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.SourceInterfaceQueries
import SilverAudit.HighNormalization

namespace SilverAudit.Shallow
open Set SignedIntervals SignedPhase
noncomputable section
set_option maxHeartbeats 4600000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- Source bounds compose across complete signed phases and checkpoints.
Every prefix, including the final query, is covered by actual supports. -/
theorem Setup.all_prefix_interfaces {n : ℕ} {D : Trajectory.Data E n} {X Y : E} (P : Setup D X Y)
    (U V : List ℝ) (b c : ℝ) (hU : 1+prefixMax U=P.t) (hV : 1+prefixMax V=P.u)
    (hneg : negativeMass U ≤ P.ε) (hsumU : U.sum+b=P.H) (hsumV : V.sum+c=P.u+P.ell)
    (hstart : D.x 0=Y) :
    ∀ p : List ℝ,p.IsPrefix (((U++[b])++(V++[c]))++List.ofFn D.steps) →
      QueryInterface P.rows P.rows_nonnegative X P.H
        (run p (Moreau.gradient (Moreau.planeEpigraph P.rows P.rows_nonnegative)) X) := by
  let S := Moreau.planeEpigraph P.rows P.rows_nonnegative
  let Pred := QueryInterface P.rows P.rows_nonnegative X P.H
  let G := firstGradient X Y P.a P.H
  let J := secondGradient Y P.a P.u
  have hfirst : ∀ p : List ℝ,p.IsPrefix U → Pred (run p (Moreau.gradient S) X) := by
    intro p hp
    have hr := run_constant_prefix p (Moreau.gradient S) X G (fun q hq =>
      (P.first_signed_query U hU hneg q (hq.trans hp)).1)
    rw [hr]
    exact (P.first_signed_query U hU hneg p hp).2
  have hsecond : ∀ p : List ℝ,p.IsPrefix V → Pred (run p (Moreau.gradient S) (-P.a • Y)) := by
    intro p hp
    have hr := run_constant_prefix p (Moreau.gradient S) (-P.a • Y) J (fun q hq =>
      (P.second_signed_query V hV q (hq.trans hp)).1)
    rw [hr]
    exact (P.second_signed_query V hV p hp).2
  have htrace := two_phase_run D S X Y P.a P.H P.t P.k P.u P.ell P.ε b c U V
    P.t_pos P.k_pos P.u_pos P.ell_pos.ne' P.a_eq P.a_pos.le P.H_eq hU hV hneg hsumU hsumV hstart
    (fun v hv hε => by obtain ⟨d,hs,hi⟩ := P.first_phase v hv hε; exact ⟨d,hs⟩)
    (fun s hs => by obtain ⟨d,hp,hi⟩ := P.second_phase s hs; exact ⟨d,hp⟩) P.preserves
  have hrunU := htrace.2.2.1
  have hrunUV := htrace.2.2.2.1
  have hrunV : run (V++[c]) (Moreau.gradient S) (-P.a • Y)=Y := by
    simpa only [run_append,hrunU] using hrunUV
  have hsecond0 : Pred (-P.a • Y) := by
    simpa only [List.sum_nil,zero_smul,sub_zero] using (P.second_signed_query V hV [] List.nil_prefix).2
  have hsuffix0 : Pred Y := by
    have hh := P.suffix_prefix_query hstart [] List.nil_prefix
    simpa only [run,List.foldl_nil] using hh
  have hfirstBlock := run_prefix_predicate_checkpoint U b (Moreau.gradient S) X Pred hfirst (by
    rw [hrunU]
    exact hsecond0)
  have hsecondBlock := run_prefix_predicate_checkpoint V c (Moreau.gradient S) (-P.a • Y) Pred hsecond (by
    rw [hrunV]
    exact hsuffix0)
  have hboth := run_prefix_predicate_append (U++[b]) (V++[c]) (Moreau.gradient S) X Pred hfirstBlock (by
    intro p hp
    rw [hrunU]
    exact hsecondBlock p hp)
  apply run_prefix_predicate_append ((U++[b])++(V++[c])) (List.ofFn D.steps) (Moreau.gradient S) X Pred hboth
  intro p hp
  rw [hrunUV]
  exact P.suffix_prefix_query hstart p hp

theorem source_bounds_of_prefix_interfaces (rows : List (E × ℝ)) (hc : ∀ r ∈ rows,0 ≤ r.2)
    (X : E) (H : ℝ) (h : List ℝ)
    (hprefix : ∀ p : List ℝ,p.IsPrefix h → QueryInterface rows hc X H
      (run p (Moreau.gradient (Moreau.planeEpigraph rows hc)) X)) :
    Trajectory.SourceBounds (Trajectory.actualData h.length (fun i => h[i.val]) (Moreau.planeEpigraph rows hc) X) H := by
  let S := Moreau.planeEpigraph rows hc
  let steps : Fin h.length → ℝ := fun i => h[i.val]
  let Q := Trajectory.actualData h.length steps S X
  have hQ0 : Q.x 0=X := Trajectory.orbit_zero h.length steps (Moreau.gradient S) X
  have hsteps : List.ofFn steps=h := List.ofFn_getElem
  intro i
  change 0 ≤ inner ℝ (Q.x 0) (Q.z i) ∧ 0 ≤ inner ℝ (Q.x 0) (Q.g i) ∧
    inner ℝ (Q.x 0) (Q.g i) ≤ 11*‖Q.x 0‖^2/(10*H) ∧ 3*inner ℝ (Q.x 0) (Q.z i)/(7*H) ≤ Q.d i
  rw [hQ0]
  change QueryInterface rows hc X H (Trajectory.orbit h.length steps (Moreau.gradient S) X i)
  unfold Trajectory.orbit
  rw [hsteps]
  exact hprefix (h.take i.val) (List.take_prefix _ _)

end
end SilverAudit.Shallow
