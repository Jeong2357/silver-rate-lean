-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighLemma
import SilverAudit.SourceInterfaceConcatenation

namespace SilverAudit.HighInterpolation
open HighParameters HighNeighborhood GramRealization SignedPhase Trajectory
noncomputable section
set_option maxHeartbeats 4600000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem clockInterface_source (θ : Param) (rows : List (Extended E × ℝ)) (X z g : Extended E)
    (hμ : 0<θ 15) (hH : 0<H1 θ) (hi : ClockInterface θ rows X z g) :
    Shallow.SourceInterface rows X (H1 θ/θ 15) z g := by
  refine ⟨hi.1,hi.2.1,?_,?_⟩
  · have heq : 11*‖X‖^2/(10*(H1 θ/θ 15))=11*θ 15*‖X‖^2/(10*H1 θ) := by
      field_simp
      <;> ring
    rw [heq]
    exact hi.2.2.1
  · have heq : 3*inner ℝ X z/(7*(H1 θ/θ 15))=(3*θ 15/(7*H1 θ))*inner ℝ X z := by
      field_simp
      <;> ring
    rw [heq]
    exact hi.2.2.2

theorem clock_query_of_gradient (θ : Param) (rows : List (Extended E × ℝ))
    (hc : ∀ r ∈ rows,0 ≤ r.2) (X x g : Extended E) (hμ : 0<θ 15) (hH : 0<H1 θ)
    (hg : Moreau.gradient (Moreau.planeEpigraph rows hc) x=g)
    (hi : ClockInterface θ rows X (x-g) g) :
    Shallow.QueryInterface rows hc X (H1 θ/θ 15) x := by
  let S := Moreau.planeEpigraph rows hc
  have hp : Moreau.proximal S x=x-g := by rw [← hg]; unfold Moreau.gradient; abel
  have hv := Moreau.plane_value_of_supports rows hc (Moreau.proximal S x) (Moreau.gradient S x)
    (Moreau.minimizingPair S x).2 (Moreau.minimizingPair_supports S x)
  have hh := clockInterface_source θ rows X (x-g) g hμ hH hi
  change Shallow.SourceInterface rows X (H1 θ/θ 15) (x-g) g at hh
  rw [← hp,← hg] at hh
  exact ⟨hh.1,hh.2.1,hh.2.2.1,by rw [← hv]; exact hh.2.2.2⟩

theorem Witness.phase_query {θ : Param} {ξ : Coordinates} {n : ℕ} {D : Data E n}
    {a₂ : ℝ} {gaps : Fin 8 → List ℝ} {steps : Fin 8 → ℝ}
    (W : Witness θ ξ n D a₂ gaps steps) (hμ : 0<θ 15) (hH : 0<H1 θ)
    (i : Fin 8) (p : List ℝ) (hp : p.IsPrefix (gaps i)) :
    Shallow.QueryInterface W.rows W.offsets W.source (H1 θ/θ 15)
      (W.phasePoint i-p.sum • W.phaseGrad i) := by
  apply clock_query_of_gradient θ W.rows W.offsets W.source _ _ hμ hH (W.phase_gradient i p hp)
  have heq : (W.phasePoint i-p.sum • W.phaseGrad i)-W.phaseGrad i=
      W.phasePoint i-W.phaseGrad i-p.sum • W.phaseGrad i := by abel
  rw [heq]
  exact W.phase_interface i p hp

theorem Witness.suffix_query {θ : Param} {ξ : Coordinates} {n : ℕ} {D : Data E n}
    {a₂ : ℝ} {gaps : Fin 8 → List ℝ} {steps : Fin 8 → ℝ}
    (W : Witness θ ξ n D a₂ gaps steps) (hμ : 0<θ 15) (hH : 0<H1 θ) (i : Fin (n+1)) :
    Shallow.QueryInterface W.rows W.offsets W.source (H1 θ/θ 15) (embedOld (D.x i)) := by
  apply clock_query_of_gradient θ W.rows W.offsets W.source _ (embedOld (D.g i)) hμ hH (W.suffix_values i).2.1
  have hs : (embedOld (D.x i) : Extended E)=embedOld (D.z i)+embedOld (D.g i) := by
    change oldEmbedding (F := EuclideanSpace ℝ (Fin 8)) (D.x i)=oldEmbedding (D.z i)+oldEmbedding (D.g i)
    rw [D.split,map_add]
  rw [hs,add_sub_cancel_right]
  exact W.suffix_interface i

theorem run_prefix_predicate_blocks (n : ℕ) (blocks : Fin n → List ℝ) (grad : E → E) (x : E) (P : E → Prop)
    (hstart : P x)
    (hblock : ∀ (i : Fin n) (p : List ℝ),p.IsPrefix (blocks i) →
      P (run (((List.ofFn blocks).take i.val).flatten++p) grad x)) :
    ∀ p : List ℝ,p.IsPrefix (List.ofFn blocks).flatten → P (run p grad x) := by
  have aux (j : Fin (n+1)) : ∀ p : List ℝ,p.IsPrefix ((List.ofFn blocks).take j.val).flatten → P (run p grad x) := by
    induction j using Fin.induction with
    | zero =>
      intro p hp
      have hp0 : p=[] := by simpa using hp
      simpa only [hp0,run,List.foldl_nil] using hstart
    | succ i ih =>
      have hi : i.val < (List.ofFn blocks).length := by simpa using i.isLt
      rw [Fin.val_succ,List.take_succ_eq_append_getElem hi,List.flatten_append,List.flatten_singleton]
      apply Shallow.run_prefix_predicate_append _ _ grad x P ih
      intro p hp
      rw [← run_append]
      exact hblock i p (by simpa using hp)
  have hh := aux (Fin.last n)
  rw [Fin.val_last,List.take_of_length_le (by simp)] at hh
  exact hh

theorem beforePhase_next (gaps : Fin 8 → List ℝ) (steps : Fin 8 → ℝ) (i : Fin 8) :
    beforePhase gaps steps i++(gaps i++[steps i])=
      ((List.ofFn (fun j => gaps j++[steps j])).take (i.val+1)).flatten := by
  have hi : i.val < (List.ofFn (fun j => gaps j++[steps j])).length := by simpa using i.isLt
  rw [List.take_succ_eq_append_getElem hi,List.flatten_append,List.flatten_singleton,List.getElem_ofFn]
  rfl

/-- All signed queries, including every selected checkpoint and every old
suffix query, carry the physical source interface required by another tile. -/
theorem Witness.all_prefix_interfaces {θ : Param} {ξ : Coordinates} {n : ℕ} {D : Data E n}
    {a₂ : ℝ} {gaps : Fin 8 → List ℝ} {steps : Fin 8 → ℝ}
    (W : Witness θ ξ n D a₂ gaps steps) (hμ : 0<θ 15) (hH : 0<H1 θ) :
    ∀ p : List ℝ,p.IsPrefix (phaseSchedule gaps steps++List.ofFn D.steps) →
      Shallow.QueryInterface W.rows W.offsets W.source (H1 θ/θ 15)
        (run p (Moreau.gradient (Moreau.planeEpigraph W.rows W.offsets)) W.source) := by
  let S := Moreau.planeEpigraph W.rows W.offsets
  let Pred := Shallow.QueryInterface W.rows W.offsets W.source (H1 θ/θ 15)
  have hphase (i : Fin 8) (p : List ℝ) (hp : p.IsPrefix (gaps i)) :
      Pred (run (beforePhase gaps steps i++p) (Moreau.gradient S) W.source) := by
    rw [W.phase_trace i p hp]
    exact W.phase_query hμ hH i p hp
  have hsuffix (p : List ℝ) (hp : p.IsPrefix (List.ofFn D.steps)) :
      Pred (run (phaseSchedule gaps steps++p) (Moreau.gradient S) W.source) := by
    have hlen : p.length ≤ n := by simpa using hp.length_le
    let i : Fin (n+1) := ⟨p.length,by omega⟩
    have ht := W.suffix_trace i
    change run (phaseSchedule gaps steps++(List.ofFn D.steps).take p.length) _ W.source=embedOld (D.x i) at ht
    rw [← List.prefix_iff_eq_take.mp hp] at ht
    rw [ht]
    exact W.suffix_query hμ hH i
  have hend (i : Fin 8) :
      Pred (run (beforePhase gaps steps i++(gaps i++[steps i])) (Moreau.gradient S) W.source) := by
    rw [beforePhase_next]
    by_cases hi : i.val+1 < 8
    · let j : Fin 8 := ⟨i.val+1,hi⟩
      simpa only [beforePhase,List.append_nil] using hphase j [] List.nil_prefix
    · have hl : (List.ofFn (fun j => gaps j++[steps j])).length ≤ i.val+1 := by simpa using Nat.le_of_not_gt hi
      rw [List.take_of_length_le hl]
      simpa only [List.append_nil,phaseSchedule] using hsuffix [] List.nil_prefix
  have hblocks (i : Fin 8) (p : List ℝ) (hp : p.IsPrefix (gaps i++[steps i])) :
      Pred (run (beforePhase gaps steps i++p) (Moreau.gradient S) W.source) := by
    have hh := Shallow.run_prefix_predicate_checkpoint (gaps i) (steps i) (Moreau.gradient S)
      (run (beforePhase gaps steps i) (Moreau.gradient S) W.source) Pred
      (by intro q hq; rw [← run_append]; exact hphase i q hq)
      (by rw [← run_append]; exact hend i)
    rw [run_append]
    exact hh p hp
  have hstart : Pred W.source := by
    simpa only [beforePhase,Fin.val_zero,List.take_zero,List.flatten_nil,List.nil_append,run,List.foldl_nil] using
      hphase 0 [] List.nil_prefix
  have hall := run_prefix_predicate_blocks 8 (fun i => gaps i++[steps i]) (Moreau.gradient S) W.source Pred hstart hblocks
  apply Shallow.run_prefix_predicate_append (phaseSchedule gaps steps) (List.ofFn D.steps) (Moreau.gradient S) W.source Pred hall
  intro p hp
  rw [← run_append]
  exact hsuffix p hp

end
end SilverAudit.HighInterpolation
