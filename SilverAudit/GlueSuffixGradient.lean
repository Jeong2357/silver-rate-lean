-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GlueActiveGradient

namespace SilverAudit.Glue.Chain
open Set
noncomputable section
set_option maxHeartbeats 800000
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {k : ℕ} (C : Chain k F)

theorem norm_sq_tailMap_le (v : Space k F) : ‖tailMap k v‖^2 ≤ ‖v‖^2 := by
  have hcoord := PiLp.norm_apply_le v.ofLp.1 (Fin.last k)
  have hfull : ‖v‖^2=‖v.ofLp.1‖^2+‖v.ofLp.2‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    change inner ℝ v.ofLp.1 v.ofLp.1+inner ℝ v.ofLp.2 v.ofLp.2=_
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  have htail : ‖tailMap k v‖^2=(v.ofLp.1 (Fin.last k))^2+‖v.ofLp.2‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    change inner ℝ (v.ofLp.1 (Fin.last k)) (v.ofLp.1 (Fin.last k))+inner ℝ v.ofLp.2 v.ofLp.2=_
    rw [real_inner_self_eq_norm_sq]
    simp
  rw [hfull,htail]
  rw [Real.norm_eq_abs] at hcoord
  nlinarith [sq_abs (v.ofLp.1 (Fin.last k)),abs_nonneg (v.ofLp.1 (Fin.last k)),norm_nonneg v.ofLp.1]

theorem suffix_minimizingPair (hk : 1 ≤ k) (ell : ℝ) (hell : ell ≤ 0)
    (x : Space k F) (u g : Moreau.SplitSpace F) (d : ℝ)
    (hv : C.tail u=d) (hs : ∀ w, d+inner ℝ g (w-u) ≤ C.tail w)
    (hx : tailMap k x=WithLp.toLp 2 (C.B (Fin.last k),0)+C.A (Fin.last k) • (u+g))
    (hu : 0 ≤ u.ofLp.1) :
    let p := Moreau.proximal (C.prefixEpigraph (Fin.last k) ell hell) (C.prefixProjection (Fin.last k) x)
    let z := C.suffixCandidate x p (C.A (Fin.last k) • g)
    Moreau.minimizingPair (C.epigraph hk ell hell) x=(z,C.potential z) := by
  dsimp only
  let P := C.prefixEpigraph (Fin.last k) ell hell
  let p := Moreau.proximal P (C.prefixProjection (Fin.last k) x)
  let z := C.suffixCandidate x p (C.A (Fin.last k) • g)
  have hp : C.prefixProjection (Fin.last k) z=p := C.suffixCandidate_prefix _ _ _
  have hz : tailMap k z=WithLp.toLp 2 (C.B (Fin.last k),0)+C.A (Fin.last k) • u := by
    rw [suffixCandidate_tail,hx]
    module
  have hz0 : z.ofLp.1 (Fin.last k)=C.B (Fin.last k)+C.A (Fin.last k)*u.ofLp.1 :=
    congrArg (fun v : Moreau.SplitSpace F => v.ofLp.1) hz
  have hfirst : C.B (Fin.last k) ≤ z.ofLp.1 (Fin.last k) := by
    rw [hz0]
    nlinarith [mul_nonneg (C.positive (Fin.last k)).le hu]
  have hK : z ∈ heightConstraint k hk ell := by
    refine C.height_from_prefix hk ell hell (Fin.last k) z ?_ hfirst ?_
    · rw [hp]
      exact (Moreau.minimizingPair_mem P (C.prefixProjection (Fin.last k) x)).2.1
    · intro hh
      simp only [Fin.val_last] at hh
      omega
  have hsup := C.suffix_supports hk ell hell (C.prefixProjection (Fin.last k) x) u g d hv hs z hp hz hfirst hK
  have hd : x-z=(C.prefixProjection (Fin.last k)).adjoint
      (Moreau.gradient P (C.prefixProjection (Fin.last k) x))+(tailMap k).adjoint (C.A (Fin.last k) • g) := by
    dsimp [z,suffixCandidate,Moreau.gradient,p]
    abel
  rw [← hd] at hsup
  exact Moreau.minimizingPair_eq_of_supports _ x z _ hsup

theorem suffix_gradient_value (hk : 1 ≤ k) (ell : ℝ) (hell : ell ≤ 0)
    (x : Space k F) (u g : Moreau.SplitSpace F) (d : ℝ)
    (hv : C.tail u=d) (hs : ∀ w, d+inner ℝ g (w-u) ≤ C.tail w)
    (hx : tailMap k x=WithLp.toLp 2 (C.B (Fin.last k),0)+C.A (Fin.last k) • (u+g))
    (hu : 0 ≤ u.ofLp.1) :
    tailMap k (Moreau.gradient (C.epigraph hk ell hell) x)=C.A (Fin.last k) • g ∧
    (C.A (Fin.last k))^2*(d+‖g‖^2/2) ≤ Moreau.envelope (C.epigraph hk ell hell) x := by
  have hm := C.suffix_minimizingPair hk ell hell x u g d hv hs hx hu
  dsimp only at hm
  let p := Moreau.proximal (C.prefixEpigraph (Fin.last k) ell hell) (C.prefixProjection (Fin.last k) x)
  let z := C.suffixCandidate x p (C.A (Fin.last k) • g)
  have hz : tailMap k z=WithLp.toLp 2 (C.B (Fin.last k),0)+C.A (Fin.last k) • u := by
    rw [suffixCandidate_tail,hx]
    module
  have hg : tailMap k (x-z)=C.A (Fin.last k) • g := by rw [map_sub,C.suffixCandidate_tail]; abel
  refine ⟨?_,?_⟩
  · change tailMap k (x-(Moreau.minimizingPair (C.epigraph hk ell hell) x).1)=_
    rw [hm]
    exact hg
  · have hterm := (C.suffix_term_support u g d hv hs z hz).1
    have hpot : C.tailTerm z ≤ C.potential z := by
      unfold potential
      exact le_add_of_nonneg_left (Finset.sum_nonneg (fun i _ => C.term_nonnegative i z))
    have hn := norm_sq_tailMap_le (x-z)
    rw [hg,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hn
    change (C.A (Fin.last k))^2*(d+‖g‖^2/2) ≤ Moreau.objective x (Moreau.minimizingPair (C.epigraph hk ell hell) x)
    rw [hm]
    change (C.A (Fin.last k))^2*(d+‖g‖^2/2) ≤ C.potential z+‖x-z‖^2/2
    rw [hterm] at hpot
    nlinarith

end
end SilverAudit.Glue.Chain
