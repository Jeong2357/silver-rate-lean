-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.PositiveSuffixNormalization

namespace SilverAudit.Shallow
open Set SignedIntervals SignedPhase
noncomputable section
set_option maxHeartbeats 4600000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

def QueryInterface (rows : List (E × ℝ)) (hc : ∀ r ∈ rows,0 ≤ r.2) (X : E) (H : ℝ) (x : E) : Prop :=
  let S := Moreau.planeEpigraph rows hc
  0 ≤ inner ℝ X (Moreau.proximal S x) ∧ 0 ≤ inner ℝ X (Moreau.gradient S x) ∧
    inner ℝ X (Moreau.gradient S x) ≤ 11*‖X‖^2/(10*H) ∧
    3*inner ℝ X (Moreau.proximal S x)/(7*H) ≤ (Moreau.minimizingPair S x).2

theorem query_interface_of_supports (rows : List (E × ℝ)) (hc : ∀ r ∈ rows,0 ≤ r.2)
    (X : E) (H : ℝ) (z g : E) (d : ℝ)
    (hs : Moreau.Supports (Moreau.planeEpigraph rows hc) z d g) (hi : SourceInterface rows X H z g) :
    QueryInterface rows hc X H (z+g) := by
  let S := Moreau.planeEpigraph rows hc
  have hp : Moreau.minimizingPair S (z+g)=(z,d) := Moreau.minimizingPair_eq_of_supports S (z+g) z d
    (by simpa only [add_sub_cancel_left] using hs)
  have hprox : Moreau.proximal S (z+g)=z := congrArg Prod.fst hp
  have hg := (Moreau.envelope_interpolates S z g d hs).1
  have hv := Moreau.plane_value_of_supports rows hc z g d hs
  change 0 ≤ inner ℝ X (Moreau.proximal S (z+g)) ∧ 0 ≤ inner ℝ X (Moreau.gradient S (z+g)) ∧
    inner ℝ X (Moreau.gradient S (z+g)) ≤ 11*‖X‖^2/(10*H) ∧
    3*inner ℝ X (Moreau.proximal S (z+g))/(7*H) ≤ (Moreau.minimizingPair S (z+g)).2
  rw [hprox,hg,hp]
  exact ⟨hi.1,hi.2.1,hi.2.2.1,by rw [← hv]; exact hi.2.2.2⟩

theorem run_prefix_predicate_append (h k : List ℝ) (grad : E → E) (x : E) (P : E → Prop)
    (hh : ∀ p : List ℝ,p.IsPrefix h → P (run p grad x))
    (hk : ∀ p : List ℝ,p.IsPrefix k → P (run p grad (run h grad x))) :
    ∀ p : List ℝ,p.IsPrefix (h++k) → P (run p grad x) := by
  intro p hp
  rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append h k) with hph | hhp
  · exact hh p hph
  · obtain ⟨r,heq⟩ := List.prefix_iff_exists_eq_append.mp hhp
    have hr : r.IsPrefix k := by rw [heq] at hp; exact (List.prefix_append_right_inj h).mp hp
    rw [heq,run_append]
    exact hk r hr

theorem run_prefix_predicate_checkpoint (h : List ℝ) (b : ℝ) (grad : E → E) (x : E) (P : E → Prop)
    (hh : ∀ p : List ℝ,p.IsPrefix h → P (run p grad x)) (hend : P (run (h++[b]) grad x)) :
    ∀ p : List ℝ,p.IsPrefix (h++[b]) → P (run p grad x) := by
  apply run_prefix_predicate_append h [b] grad x P hh
  intro p hp
  have heq : p=[] ∨ p=[b] := by
    cases p with
    | nil => exact Or.inl rfl
    | cons a p =>
      obtain ⟨hab,htail⟩ := List.cons_prefix_cons.mp hp
      have hp0 : p=[] := by simpa using htail
      rw [hab,hp0]
      exact Or.inr rfl
  rcases heq with rfl | rfl
  · exact hh h (List.prefix_refl h)
  · rwa [← run_append]

theorem Setup.first_signed_query {n : ℕ} {D : Trajectory.Data E n} {X Y : E} (P : Setup D X Y)
    (U : List ℝ) (hU : 1+prefixMax U=P.t) (hneg : negativeMass U ≤ P.ε)
    (p : List ℝ) (hp : p.IsPrefix U) :
    let S := Moreau.planeEpigraph P.rows P.rows_nonnegative
    Moreau.gradient S (X-p.sum • firstGradient X Y P.a P.H)=firstGradient X Y P.a P.H ∧
      QueryInterface P.rows P.rows_nonnegative X P.H (X-p.sum • firstGradient X Y P.a P.H) := by
  dsimp only
  have hlo := prefix_sum_lower p U hp
  have hhi := prefix_sum_le_prefixMax p U hp
  have hvlo : P.k/P.H ≤ 1-(p.sum+1)/P.H := by
    apply (div_le_iff₀ P.height_pos).mpr
    have heq : (1-(p.sum+1)/P.H)*P.H=P.H-(p.sum+1) := by field_simp [P.height_pos.ne'] <;> ring
    rw [heq]
    linarith only [hhi,hU,P.H_eq]
  have hvhi : 1-(p.sum+1)/P.H ≤ 1+P.ε/P.H := by
    have hh := div_le_div_of_nonneg_right (show -(p.sum+1) ≤ P.ε by linarith only [hlo,hneg]) P.height_pos.le
    rw [neg_div] at hh
    linarith only [hh]
  obtain ⟨d,hs,hi⟩ := P.first_phase _ hvlo hvhi
  rw [first_query_identity X Y P.a P.H p.sum]
  exact ⟨(Moreau.envelope_interpolates _ _ _ d hs).1,query_interface_of_supports _ _ X P.H _ _ d hs hi⟩

theorem Setup.second_signed_query {n : ℕ} {D : Trajectory.Data E n} {X Y : E} (P : Setup D X Y)
    (V : List ℝ) (hV : 1+prefixMax V=P.u) (p : List ℝ) (hp : p.IsPrefix V) :
    let S := Moreau.planeEpigraph P.rows P.rows_nonnegative
    Moreau.gradient S (-P.a • Y-p.sum • secondGradient Y P.a P.u)=secondGradient Y P.a P.u ∧
      QueryInterface P.rows P.rows_nonnegative X P.H (-P.a • Y-p.sum • secondGradient Y P.a P.u) := by
  dsimp only
  have hhi := prefix_sum_le_prefixMax p V hp
  have hb : 0 ≤ P.a*(1-(p.sum+1)/P.u) := mul_nonneg P.a_pos.le (by
    have hh := (div_le_one P.u_pos).mpr (show p.sum+1 ≤ P.u by linarith only [hhi,hV])
    linarith only [hh])
  obtain ⟨d,hs,hi⟩ := P.second_phase _ hb
  rw [second_query_identity Y P.a P.u p.sum]
  exact ⟨(Moreau.envelope_interpolates _ _ _ d hs).1,query_interface_of_supports _ _ X P.H _ _ d hs hi⟩

theorem Setup.suffix_prefix_query {n : ℕ} {D : Trajectory.Data E n} {X Y : E} (P : Setup D X Y)
    (hstart : D.x 0=Y) (p : List ℝ) (hp : p.IsPrefix (List.ofFn D.steps)) :
    QueryInterface P.rows P.rows_nonnegative X P.H
      (run p (Moreau.gradient (Moreau.planeEpigraph P.rows P.rows_nonnegative)) Y) := by
  have hlen : p.length ≤ n := by simpa only [List.length_ofFn] using hp.length_le
  let i : Fin (n+1) := ⟨p.length,by omega⟩
  have hgrad : ∀ j,Moreau.gradient (Moreau.planeEpigraph P.rows P.rows_nonnegative) (D.x j)=D.g j := by
    intro j
    rw [D.split j]
    exact (Moreau.envelope_interpolates _ _ _ _ (P.preserves j)).1
  have hrun := D.follow n (LinearMap.id : E →ₗ[ℝ] E) _ hgrad i
  change run ((List.ofFn D.steps).take p.length) _ (D.x 0)=D.x i at hrun
  rw [hstart,← List.prefix_iff_eq_take.mp hp] at hrun
  rw [hrun]
  have hi := query_interface_of_supports P.rows P.rows_nonnegative X P.H (D.z i) (D.g i) (D.d i)
    (P.preserves i) (P.suffix_interface i)
  rwa [← D.split i] at hi

end
end SilverAudit.Shallow
