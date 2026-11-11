-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ShallowSignedPhases

namespace SilverAudit.Shallow
open Set SignedPhase SignedIntervals
noncomputable section
set_option maxHeartbeats 4200000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def SourceInterface (rows : List (E × ℝ)) (X : E) (H : ℝ) (z g : E) : Prop :=
  0 ≤ inner ℝ X z ∧ 0 ≤ inner ℝ X g ∧ inner ℝ X g ≤ 11*‖X‖^2/(10*H) ∧
    3*inner ℝ X z/(7*H) ≤ Moreau.planeMaximum rows z

/-- Explicit finite numerical conditions for the two-plane construction.
They concern the original data and actual scalar parameters, not a
supplied interpolation function or an existence hypothesis. -/
structure Setup {n : ℕ} (D : Trajectory.Data E n) (X Y : E) where
  t : ℝ
  k : ℝ
  u : ℝ
  ell : ℝ
  a : ℝ
  H : ℝ
  F : ℝ
  Z : ℝ
  ε : ℝ
  L : ℝ
  t_pos : 0<t
  k_pos : 0<k
  u_pos : 0<u
  ell_pos : 0<ell
  H_eq : H=t+k
  a_eq : a=u/ell
  F_pos : 0<F
  Z_nonneg : 0 ≤ Z
  coefficient : a*F ≤ H
  orthogonal : inner ℝ X Y=0
  old_position : ∀ i,inner ℝ X (D.z i)=0
  old_gradient : ∀ i,inner ℝ (D.g i) X=0
  old_height : ∀ i,0 ≤ inner ℝ Y (D.z i) ∧ max (inner ℝ Y (D.z i)-Z*‖Y‖^2) 0/F ≤ D.d i
  old_slope : ∀ i,0 ≤ inner ℝ (D.g i) Y ∧ inner ℝ (D.g i) Y ≤ L
  norm_bound : a^2*(t*(H+u)/(k*u))*‖Y‖^2+(H^2/k)*(a*‖Y‖^2*Z/H) ≤ ‖X‖^2
  height_bound : (7/4)*((t/k)*a^2*‖Y‖^2+(H^2/k)*(a*‖Y‖^2*Z/H)) ≤ ‖X‖^2
  overshoot_bound : (ε/H)*a*L ≤ ‖X‖^2/H-a*‖Y‖^2*Z/H

def Setup.offset {n : ℕ} {D : Trajectory.Data E n} {X Y : E} (P : Setup D X Y) : ℝ := P.a*‖Y‖^2*P.Z/P.H
def Setup.rows {n : ℕ} {D : Trajectory.Data E n} {X Y : E} (P : Setup D X Y) : List (E × ℝ) :=
  extendedRows D X Y P.a P.H P.u P.offset

theorem Setup.height_pos {n : ℕ} {D : Trajectory.Data E n} {X Y : E} (P : Setup D X Y) : 0<P.H := by
  rw [P.H_eq]
  exact add_pos P.t_pos P.k_pos

theorem Setup.a_pos {n : ℕ} {D : Trajectory.Data E n} {X Y : E} (P : Setup D X Y) : 0<P.a := by
  rw [P.a_eq]
  exact div_pos P.u_pos P.ell_pos

theorem Setup.offset_nonneg {n : ℕ} {D : Trajectory.Data E n} {X Y : E} (P : Setup D X Y) : 0 ≤ P.offset := by
  exact div_nonneg (mul_nonneg (mul_nonneg P.a_pos.le (sq_nonneg _)) P.Z_nonneg) P.height_pos.le

theorem Setup.rows_nonnegative {n : ℕ} {D : Trajectory.Data E n} {X Y : E} (P : Setup D X Y) :
    ∀ r ∈ P.rows,0 ≤ r.2 := extendedRows_nonnegative D X Y P.a P.H P.u P.offset P.offset_nonneg

theorem Setup.preserves {n : ℕ} {D : Trajectory.Data E n} {X Y : E} (P : Setup D X Y) :
    ∀ i,Moreau.Supports (Moreau.planeEpigraph P.rows P.rows_nonnegative) (D.z i) (D.d i) (D.g i) :=
  extendedRows_preserves D X Y P.a P.H P.u P.Z P.F P.a_pos.le P.height_pos P.u_pos P.Z_nonneg P.F_pos
    P.coefficient P.old_position (fun i => (P.old_height i).1) (fun i => (P.old_height i).2)

theorem Setup.first_phase {n : ℕ} {D : Trajectory.Data E n} {X Y : E} (P : Setup D X Y)
    (v : ℝ) (hv : P.k/P.H ≤ v) (hvε : v ≤ 1+P.ε/P.H) :
    ∃ d : ℝ,Moreau.Supports (Moreau.planeEpigraph P.rows P.rows_nonnegative)
      (firstPoint X Y P.a v) d (firstGradient X Y P.a P.H) ∧
      SourceInterface P.rows X P.H (firstPoint X Y P.a v) (firstGradient X Y P.a P.H) := by
  have hh := extendedRows_first_phase D X Y P.a P.H P.u P.offset P.t P.k P.ε P.L v
    P.t_pos P.k_pos P.u_pos P.H_eq P.a_pos.le P.offset_nonneg P.orthogonal P.norm_bound P.height_bound
    P.overshoot_bound P.old_gradient P.old_slope hv hvε
  have hg : inner ℝ X (firstGradient X Y P.a P.H)=‖X‖^2/P.H := by
    simp only [firstGradient,real_inner_smul_right,inner_add_right,P.orthogonal,mul_zero,add_zero,real_inner_self_eq_norm_sq]
    ring
  refine ⟨_,hh.1,hh.2.1,?_,?_,?_⟩
  · rw [hg]
    exact div_nonneg (sq_nonneg _) P.height_pos.le
  · rw [hg]
    have heq : 11*‖X‖^2/(10*P.H)=(11/10)*(‖X‖^2/P.H) := by ring
    rw [heq]
    nlinarith only [div_nonneg (sq_nonneg ‖X‖) P.height_pos.le]
  · exact hh.2.2.trans_eq (Moreau.plane_value_of_supports P.rows P.rows_nonnegative _ _ _ hh.1).symm

theorem Setup.second_phase {n : ℕ} {D : Trajectory.Data E n} {X Y : E} (P : Setup D X Y)
    (b : ℝ) (hb : 0 ≤ b) :
    ∃ d : ℝ,Moreau.Supports (Moreau.planeEpigraph P.rows P.rows_nonnegative) (-b • Y) d (secondGradient Y P.a P.u) ∧
      SourceInterface P.rows X P.H (-b • Y) (secondGradient Y P.a P.u) := by
  have hs := extendedRows_second_phase D X Y P.a P.H P.u P.offset b P.a_pos.le P.height_pos P.u_pos P.offset_nonneg
    hb P.orthogonal (fun i => (P.old_slope i).1)
  refine ⟨_,hs,?_,?_,?_,?_⟩
  · simp only [real_inner_smul_right,P.orthogonal,mul_zero,le_refl]
  · simp only [secondGradient,real_inner_smul_right,P.orthogonal,mul_zero,le_refl]
  · simp only [secondGradient,real_inner_smul_right,P.orthogonal,mul_zero]
    exact div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (by norm_num) P.height_pos.le)
  · simp only [real_inner_smul_right,P.orthogonal,mul_zero,div_zero,zero_div]
    exact Moreau.planeMaximum_nonnegative _ _

theorem Setup.suffix_interface {n : ℕ} {D : Trajectory.Data E n} {X Y : E} (P : Setup D X Y) (i : Fin (n+1)) :
    SourceInterface P.rows X P.H (D.z i) (D.g i) := by
  have hg : inner ℝ X (D.g i)=0 := by rw [real_inner_comm]; exact P.old_gradient i
  unfold SourceInterface
  rw [P.old_position i,hg]
  simp only [mul_zero,zero_div]
  exact ⟨le_rfl,le_rfl,div_nonneg (by positivity)
    (mul_nonneg (by norm_num) P.height_pos.le),Moreau.planeMaximum_nonnegative _ _⟩

variable [ProperSpace E]

/-- A concrete convex 1-smooth function realizes both signed phases and
preserves every original suffix value and gradient. -/
theorem finite_realization {n : ℕ} (D : Trajectory.Data E n) (X Y : E) (P : Setup D X Y)
    (U V : List ℝ) (b c : ℝ) (hU : 1+prefixMax U=P.t) (hV : 1+prefixMax V=P.u)
    (hneg : negativeMass U ≤ P.ε) (hsumU : U.sum+b=P.H) (hsumV : V.sum+c=P.u+P.ell)
    (hstart : D.x 0=Y) :
    let S := Moreau.planeEpigraph P.rows P.rows_nonnegative
    ConvexOn ℝ univ (Moreau.envelope S) ∧
      (∀ x,HasGradientAt (Moreau.envelope S) (Moreau.gradient S x) x) ∧
      (∀ x y,‖Moreau.gradient S x-Moreau.gradient S y‖ ≤ ‖x-y‖) ∧
      Moreau.envelope S 0=0 ∧ (∀ x,0 ≤ Moreau.envelope S x) ∧
      run (U++[b]) (Moreau.gradient S) X=-P.a • Y ∧
      run ((U++[b])++(V++[c])) (Moreau.gradient S) X=Y ∧
      ∀ i : Fin (n+1),
        run (((U++[b])++(V++[c]))++(List.ofFn D.steps).take i.val) (Moreau.gradient S) X=D.x i ∧
        Moreau.gradient S (D.x i)=D.g i ∧ Moreau.envelope S (D.x i)=D.d i+‖D.g i‖^2/2 := by
  dsimp only
  let S := Moreau.planeEpigraph P.rows P.rows_nonnegative
  have hr := two_phase_run D S X Y P.a P.H P.t P.k P.u P.ell P.ε b c U V
    P.t_pos P.k_pos P.u_pos P.ell_pos.ne' P.a_eq P.a_pos.le P.H_eq hU hV hneg hsumU hsumV hstart
    (fun v hv hε => by obtain ⟨d,hs,hi⟩ := P.first_phase v hv hε; exact ⟨d,hs⟩)
    (fun s hs => by obtain ⟨d,hp,hi⟩ := P.second_phase s hs; exact ⟨d,hp⟩) P.preserves
  exact ⟨Moreau.envelope_convex S,Moreau.envelope_hasGradientAt S,Moreau.gradient_lipschitz S,
    Moreau.envelope_zero S,Moreau.envelope_nonnegative S,hr.2.2⟩

end
end SilverAudit.Shallow
