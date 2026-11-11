-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GlueSupports

namespace SilverAudit.Glue.Chain
open Set
noncomputable section
set_option maxHeartbeats 800000
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {k : ℕ} (C : Chain k F)

theorem height_from_prefix (hk : 1 ≤ k) (ell : ℝ) (hell : ell ≤ 0) (q : Fin (k+1))
    (z : Space k F) (hp : C.prefixProjection q z ∈ prefixHeightConstraint q.val ell)
    (hb : C.B q ≤ z.ofLp.1 q)
    (hfirst : q.val=0 → ell ≤ z.ofLp.1 ⟨1,by omega⟩) : z ∈ heightConstraint k hk ell := by
  by_cases hq : 2 ≤ q.val
  · have hh : ell ≤ (C.prefixProjection q z) ⟨1,by omega⟩ := by
      simpa only [prefixHeightConstraint,dif_pos hq,mem_setOf_eq] using hp
    exact hh
  · by_cases h1 : q.val=1
    · have he : q=(⟨1,by omega⟩ : Fin (k+1)) := Fin.ext h1
      change ell ≤ z.ofLp.1 ⟨1,by omega⟩
      rw [← he]
      exact hell.trans ((C.shift_nonnegative q).trans hb)
    · exact hfirst (by omega)

theorem active_minimizingPair (hk : 1 ≤ k) (ell : ℝ) (hell : ell ≤ 0) (i : Fin k)
    (x : Space k F) (u g : Arc.Plane) (d : ℝ)
    (hv : C.ψ i u=d) (hs : ∀ w, d+inner ℝ g (w-u) ≤ C.ψ i w)
    (hx : pairMap k i x=Arc.vec (C.B i.castSucc) 0+C.A i.castSucc • (u+g))
    (hu : 0 ≤ u 0) (hunext : u 1 ≤ C.τ i)
    (hzero : ∀ t : Fin (k+1), i.val+1 < t.val → x.ofLp.1 t=0)
    (htail : x.ofLp.2=0)
    (hquery : i.val=0 → ell ≤ C.A i.castSucc*u 1) :
    let p := Moreau.proximal (C.prefixEpigraph i.castSucc ell hell) (C.prefixProjection i.castSucc x)
    let z := C.activeCandidate i x p (C.A i.castSucc • g)
    Moreau.minimizingPair (C.epigraph hk ell hell) x=(z,C.potential z) := by
  dsimp only
  let P := C.prefixEpigraph i.castSucc ell hell
  let p := Moreau.proximal P (C.prefixProjection i.castSucc x)
  let z := C.activeCandidate i x p (C.A i.castSucc • g)
  have hp : C.prefixProjection i.castSucc z=p := C.activeCandidate_prefix _ _ _ _
  have hz : pairMap k i z=Arc.vec (C.B i.castSucc) 0+C.A i.castSucc • u := by
    rw [activeCandidate_pair,hx]
    module
  have hz0 : z.ofLp.1 i.castSucc=C.B i.castSucc+C.A i.castSucc*u 0 :=
    congrArg (fun v : Arc.Plane => v 0) hz
  have hz1 : z.ofLp.1 i.succ=C.A i.castSucc*u 1 := by
    have h := congrArg (fun v : Arc.Plane => v 1) hz
    change z.ofLp.1 i.succ=0+C.A i.castSucc*u 1 at h
    simpa only [zero_add] using h
  have hfirst : C.B i.castSucc ≤ z.ofLp.1 i.castSucc := by rw [hz0]; nlinarith [mul_nonneg (C.positive i.castSucc).le hu]
  have hnext : z.ofLp.1 i.succ ≤ C.B i.succ := by
    rw [hz1,C.next_shift]
    exact mul_le_mul_of_nonneg_left hunext (C.positive _).le
  have hzeroz (t : Fin (k+1)) (ht : i.val+1 < t.val) : z.ofLp.1 t=0 :=
    (C.activeCandidate_right i x p _ t ht).trans (hzero t ht)
  have htailz : z.ofLp.2=0 := (C.activeCandidate_tail i x p _).trans htail
  have hK : z ∈ heightConstraint k hk ell := by
    refine C.height_from_prefix hk ell hell i.castSucc z ?_ hfirst ?_
    · rw [hp]
      exact (Moreau.minimizingPair_mem P (C.prefixProjection i.castSucc x)).2.1
    · intro hi
      have he : i.succ=(⟨1,by omega⟩ : Fin (k+1)) := Fin.ext (by change i.val+1=1; simpa using hi)
      rw [← he,hz1]
      exact hquery hi
  have hsup := C.active_supports hk ell hell i (C.prefixProjection i.castSucc x) u g d hv hs z hp hz
    hfirst hnext hzeroz htailz hK
  have hd : x-z=(C.prefixProjection i.castSucc).adjoint
      (Moreau.gradient P (C.prefixProjection i.castSucc x))+(pairMap k i).adjoint (C.A i.castSucc • g) := by
    dsimp [z,activeCandidate,Moreau.gradient,p]
    abel
  rw [← hd] at hsup
  exact Moreau.minimizingPair_eq_of_supports _ x z _ hsup

theorem active_gradient (hk : 1 ≤ k) (ell : ℝ) (hell : ell ≤ 0) (i : Fin k)
    (x : Space k F) (u g : Arc.Plane) (d : ℝ)
    (hv : C.ψ i u=d) (hs : ∀ w, d+inner ℝ g (w-u) ≤ C.ψ i w)
    (hx : pairMap k i x=Arc.vec (C.B i.castSucc) 0+C.A i.castSucc • (u+g))
    (hu : 0 ≤ u 0) (hunext : u 1 ≤ C.τ i)
    (hzero : ∀ t : Fin (k+1), i.val+1 < t.val → x.ofLp.1 t=0)
    (htail : x.ofLp.2=0) (hquery : i.val=0 → ell ≤ C.A i.castSucc*u 1) :
    pairMap k i (Moreau.gradient (C.epigraph hk ell hell) x)=C.A i.castSucc • g ∧
    (∀ t : Fin (k+1), i.val+1 < t.val → (Moreau.gradient (C.epigraph hk ell hell) x).ofLp.1 t=0) ∧
    (Moreau.gradient (C.epigraph hk ell hell) x).ofLp.2=0 := by
  have hm := C.active_minimizingPair hk ell hell i x u g d hv hs hx hu hunext hzero htail hquery
  dsimp only at hm
  simp only [Moreau.gradient,Moreau.proximal,hm,Prod.fst] 
  refine ⟨?_,?_,?_⟩
  · rw [map_sub,C.activeCandidate_pair]
    abel
  · intro t ht
    change x.ofLp.1 t-(C.activeCandidate i x _ _).ofLp.1 t=0
    rw [C.activeCandidate_right i x _ _ t ht,sub_self]
  · change x.ofLp.2-(C.activeCandidate i x _ _).ofLp.2=0
    rw [C.activeCandidate_tail,sub_self]

end
end SilverAudit.Glue.Chain
