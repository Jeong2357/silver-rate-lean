-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GluePointValues

namespace SilverAudit.Glue.Chain
open Set
noncomputable section
set_option maxHeartbeats 800000
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {k : ℕ} (C : Chain k F)

theorem prefix_support (q : Fin (k+1)) (ell : ℝ) (hell : ell ≤ 0)
    (x w : EuclideanSpace ℝ (Fin q.val)) (hw : w ∈ prefixHeightConstraint q.val ell) :
    C.prefixPotential q (Moreau.proximal (C.prefixEpigraph q ell hell) x)+
      inner ℝ (Moreau.gradient (C.prefixEpigraph q ell hell) x)
        (w-Moreau.proximal (C.prefixEpigraph q ell hell) x) ≤ C.prefixPotential q w := by
  have hs := Moreau.minimizingPair_supports (C.prefixEpigraph q ell hell) x
  have hm : (w,C.prefixPotential q w) ∈ (C.prefixEpigraph q ell hell).carrier :=
    ⟨by change C.prefixPotential q w ≤ C.prefixPotential q w; rfl,hw,mem_univ _⟩
  have h := hs.2 _ hm
  rw [C.prefix_minimum_height] at h
  exact h

theorem active_term_support (i : Fin k) (u g : Arc.Plane) (d : ℝ)
    (hv : C.ψ i u=d) (hs : ∀ w, d+inner ℝ g (w-u) ≤ C.ψ i w)
    (z : Space k F) (hz : pairMap k i z=Arc.vec (C.B i.castSucc) 0+C.A i.castSucc • u) :
    C.term i z=(C.A i.castSucc)^2*d ∧
    ∀ w, (C.A i.castSucc)^2*d+inner ℝ ((pairMap k i).adjoint (C.A i.castSucc • g)) (w-z) ≤ C.term i w := by
  have hL : pairMap k i z-Arc.vec (C.B i.castSucc) 0=C.A i.castSucc • u := by rw [hz]; abel
  simpa only [term,map_smul] using AffinePotentials.scaled_support _ (C.positive _).ne'
    (pairMap k i) (Arc.vec (C.B i.castSucc) 0) (C.ψ i) u g d hv hs z hL

theorem suffix_term_support (u g : Moreau.SplitSpace F) (d : ℝ)
    (hv : C.tail u=d) (hs : ∀ w, d+inner ℝ g (w-u) ≤ C.tail w)
    (z : Space k F) (hz : tailMap k z=WithLp.toLp 2 (C.B (Fin.last k),0)+C.A (Fin.last k) • u) :
    C.tailTerm z=(C.A (Fin.last k))^2*d ∧
    ∀ w, (C.A (Fin.last k))^2*d+inner ℝ ((tailMap k).adjoint (C.A (Fin.last k) • g)) (w-z) ≤ C.tailTerm w := by
  have hL : tailMap k z-WithLp.toLp 2 (C.B (Fin.last k),0)=C.A (Fin.last k) • u := by rw [hz]; abel
  simpa only [tailTerm,map_smul] using AffinePotentials.scaled_support _ (C.positive _).ne'
    (tailMap k) (WithLp.toLp 2 (C.B (Fin.last k),0)) C.tail u g d hv hs z hL

/-- A supporting plane of the constructed full potential, using the actual
prefix proximal minimizer. All comparisons refer to the explicit sum of functions. -/
theorem active_supports (hk : 1 ≤ k) (ell : ℝ) (hell : ell ≤ 0) (i : Fin k)
    (x : EuclideanSpace ℝ (Fin i.castSucc.val)) (u g : Arc.Plane) (d : ℝ)
    (hv : C.ψ i u=d) (hs : ∀ w, d+inner ℝ g (w-u) ≤ C.ψ i w)
    (z : Space k F) (hp : C.prefixProjection i.castSucc z=Moreau.proximal (C.prefixEpigraph i.castSucc ell hell) x)
    (hz : pairMap k i z=Arc.vec (C.B i.castSucc) 0+C.A i.castSucc • u)
    (hfirst : C.B i.castSucc ≤ z.ofLp.1 i.castSucc)
    (hnext : z.ofLp.1 i.succ ≤ C.B i.succ)
    (hzero : ∀ t : Fin (k+1), i.val+1 < t.val → z.ofLp.1 t=0)
    (htail : z.ofLp.2=0) (hK : z ∈ heightConstraint k hk ell) :
    Moreau.Supports (C.epigraph hk ell hell) z (C.potential z)
      ((C.prefixProjection i.castSucc).adjoint (Moreau.gradient (C.prefixEpigraph i.castSucc ell hell) x)+
        (pairMap k i).adjoint (C.A i.castSucc • g)) := by
  obtain ⟨hvalue,hactive⟩ := C.active_term_support i u g d hv hs z hz
  have he := C.prefix_active_value i z hfirst hnext hzero htail
  rw [hp,hvalue] at he
  refine ⟨⟨by change C.potential z ≤ C.potential z; rfl,hK,mem_univ _⟩,fun w hw => ?_⟩
  have hprefix := C.prefix_support i.castSucc ell hell x (C.prefixProjection i.castSucc w.1)
    (C.projection_heightConstraint hk ell i.castSucc w.1 hw.2.1)
  have h1 := hactive w.1
  have h2 := C.prefix_active_lower i w.1
  have h3 : C.potential w.1 ≤ w.2 := hw.1
  rw [inner_add_left,ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left,map_sub,hp] 
  rw [ContinuousLinearMap.adjoint_inner_left] at h1
  rw [he]
  linarith

theorem suffix_supports (hk : 1 ≤ k) (ell : ℝ) (hell : ell ≤ 0)
    (x : EuclideanSpace ℝ (Fin (Fin.last k).val)) (u g : Moreau.SplitSpace F) (d : ℝ)
    (hv : C.tail u=d) (hs : ∀ w, d+inner ℝ g (w-u) ≤ C.tail w)
    (z : Space k F) (hp : C.prefixProjection (Fin.last k) z=Moreau.proximal (C.prefixEpigraph (Fin.last k) ell hell) x)
    (hz : tailMap k z=WithLp.toLp 2 (C.B (Fin.last k),0)+C.A (Fin.last k) • u)
    (hfirst : C.B (Fin.last k) ≤ z.ofLp.1 (Fin.last k)) (hK : z ∈ heightConstraint k hk ell) :
    Moreau.Supports (C.epigraph hk ell hell) z (C.potential z)
      ((C.prefixProjection (Fin.last k)).adjoint (Moreau.gradient (C.prefixEpigraph (Fin.last k) ell hell) x)+
        (tailMap k).adjoint (C.A (Fin.last k) • g)) := by
  obtain ⟨hvalue,hactive⟩ := C.suffix_term_support u g d hv hs z hz
  have he := C.prefix_suffix_value z hfirst
  rw [hp,hvalue] at he
  refine ⟨⟨by change C.potential z ≤ C.potential z; rfl,hK,mem_univ _⟩,fun w hw => ?_⟩
  have hprefix := C.prefix_support (Fin.last k) ell hell x (C.prefixProjection (Fin.last k) w.1)
    (C.projection_heightConstraint hk ell (Fin.last k) w.1 hw.2.1)
  have h1 := hactive w.1
  have h2 := C.prefix_suffix_lower w.1
  have h3 : C.potential w.1 ≤ w.2 := hw.1
  rw [inner_add_left,ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left,map_sub,hp,he]
  rw [ContinuousLinearMap.adjoint_inner_left] at h1
  linarith

end
end SilverAudit.Glue.Chain
