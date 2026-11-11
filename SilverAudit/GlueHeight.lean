-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GlueFrozen

namespace SilverAudit.Glue.Chain
open Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 800000
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {k : ℕ} (C : Chain k F)

theorem term_le_potential (i : Fin k) (x : Space k F) : C.term i x ≤ C.potential x := by
  have h := Finset.single_le_sum (s := (Finset.univ : Finset (Fin k)))
    (f := fun j => C.term j x) (fun j _ => C.term_nonnegative j x) (Finset.mem_univ i)
  exact h.trans (le_add_of_nonneg_right (C.tailTerm_nonnegative x))

theorem minimum_height (hk : 1 ≤ k) (ell : ℝ) (hell : ell ≤ 0) (x : Space k F) :
    (Moreau.minimizingPair (C.epigraph hk ell hell) x).2=
      C.potential (Moreau.proximal (C.epigraph hk ell hell) x) := by
  let S := C.epigraph hk ell hell
  have hm := Moreau.minimizingPair_mem S x
  have hs := Moreau.minimizingPair_supports S x
  have hq : (Moreau.proximal S x,C.potential (Moreau.proximal S x)) ∈ S.carrier :=
    ⟨by change C.potential (Moreau.proximal S x) ≤ C.potential (Moreau.proximal S x); rfl,hm.2⟩
  have hlo : C.potential (Moreau.proximal S x) ≤ (Moreau.minimizingPair S x).2 := hm.1
  have h := hs.2 _ hq
  change (Moreau.minimizingPair S x).2+inner ℝ (Moreau.gradient S x)
    (Moreau.proximal S x-Moreau.proximal S x) ≤ C.potential (Moreau.proximal S x) at h
  rw [sub_self,inner_zero_right,add_zero] at h
  exact le_antisymm h hlo

/-- The height and source-gradient bounds during the first arc, for the
actual proximal point of the full coupled potential. -/
theorem first_query_interface (hk : 1 ≤ k) (ell : ℝ) (hell : ell ≤ 0)
    (hA : C.A 0=1) (hB : C.B 0=0) (D c Z : ℝ)
    (u g : Arc.Plane) (d : ℝ)
    (hv : C.ψ ⟨0,by omega⟩ u=d)
    (hs : ∀ w, d+inner ℝ g (w-u) ≤ C.ψ ⟨0,by omega⟩ w)
    (hu : 0 ≤ u 0) (hunext : u 1 ≤ C.τ ⟨0,by omega⟩) (huell : ell ≤ u 1)
    (hheight : D⁻¹*max (u 0-Z) 0 ≤ d) (hg : 0 ≤ g 0 ∧ g 0 ≤ c/D)
    (x : Space k F) (hx : pairMap k ⟨0,by omega⟩ x=u+g)
    (hzero : ∀ t : Fin (k+1), 1 < t.val → x.ofLp.1 t=0) (htail : x.ofLp.2=0) :
    0 ≤ (Moreau.proximal (C.epigraph hk ell hell) x).ofLp.1 0 ∧
    D⁻¹*max ((Moreau.proximal (C.epigraph hk ell hell) x).ofLp.1 0-Z) 0 ≤
      (Moreau.minimizingPair (C.epigraph hk ell hell) x).2 ∧
    0 ≤ (Moreau.gradient (C.epigraph hk ell hell) x).ofLp.1 0 ∧
    (Moreau.gradient (C.epigraph hk ell hell) x).ofLp.1 0 ≤ c/D := by
  let i : Fin k := ⟨0,by omega⟩
  have hi : i.castSucc=(0 : Fin (k+1)) := Fin.ext rfl
  have hAz : C.A i.castSucc=1 := hi ▸ hA
  have hBz : C.B i.castSucc=0 := hi ▸ hB
  have hx' : pairMap k i x=Arc.vec (C.B i.castSucc) 0+C.A i.castSucc • (u+g) := by
    rw [hAz,hBz,one_smul]
    simpa only [show Arc.vec 0 0=0 from by ext j; fin_cases j <;> simp [Arc.vec],zero_add] using hx
  have hq : i.val=0 → ell ≤ C.A i.castSucc*u 1 := by intro _; rw [hAz,one_mul]; exact huell
  have hm := C.active_minimizingPair hk ell hell i x u g d hv hs hx' hu hunext hzero htail hq
  dsimp only at hm
  have hprox : pairMap k i (Moreau.proximal (C.epigraph hk ell hell) x)=u := by
    change pairMap k i (Moreau.minimizingPair (C.epigraph hk ell hell) x).1=u
    rw [hm,C.activeCandidate_pair,hAz,one_smul,hx]
    abel
  have hgrad := (C.active_gradient hk ell hell i x u g d hv hs hx' hu hunext hzero htail hq).1
  rw [hAz,one_smul] at hgrad
  have hz0 : (Moreau.proximal (C.epigraph hk ell hell) x).ofLp.1 0=u 0 := congrArg (fun v : Arc.Plane => v 0) hprox
  have hg0 : (Moreau.gradient (C.epigraph hk ell hell) x).ofLp.1 0=g 0 := congrArg (fun v : Arc.Plane => v 0) hgrad
  have hterm : C.term i (Moreau.proximal (C.epigraph hk ell hell) x)=d := by
    unfold term AffinePotentials.scaled
    rw [hAz,hBz,hprox]
    simpa only [show Arc.vec 0 0=0 from by ext j; fin_cases j <;> simp [Arc.vec],sub_zero,inv_one,one_smul,one_pow,one_mul] using hv
  refine ⟨by rw [hz0]; exact hu,?_,by rw [hg0]; exact hg.1,by rw [hg0]; exact hg.2⟩
  rw [hz0,C.minimum_height]
  exact hheight.trans (hterm ▸ C.term_le_potential i _)

/-- Once the first coordinate is zero, all remaining source-interface bounds
follow from the genuine coordinate-freezing theorem and nonnegativity. -/
theorem frozen_interface (hk : 1 ≤ k) (ell : ℝ) (hell : ell ≤ 0)
    (hA : C.A 0=1) (hB : C.B 0=0)
    (hzero : ∀ y, ell ≤ y → C.ψ ⟨0,by omega⟩ (Arc.vec 0 y)=0)
    (D c Z : ℝ) (hD : 0 < D) (hc : 0 ≤ c) (hZ : 0 ≤ Z)
    (n : ℕ) (steps : Fin n → ℝ) (x : Space k F) (hx : x.ofLp.1 0=0) :
    ∀ t : Fin (n+1),
      let q := Trajectory.orbit n steps (Moreau.gradient (C.epigraph hk ell hell)) x t
      0 ≤ (Moreau.proximal (C.epigraph hk ell hell) q).ofLp.1 0 ∧
      D⁻¹*max ((Moreau.proximal (C.epigraph hk ell hell) q).ofLp.1 0-Z) 0 ≤
        (Moreau.minimizingPair (C.epigraph hk ell hell) q).2 ∧
      0 ≤ (Moreau.gradient (C.epigraph hk ell hell) q).ofLp.1 0 ∧
      (Moreau.gradient (C.epigraph hk ell hell) q).ofLp.1 0 ≤ c/D := by
  have h := Moreau.frozen_orbit (C.epigraph hk ell hell) (chainBasis k 0) chainBasis_zero_norm_sq
    (C.erases_first hk ell hell hA hB hzero) n steps x (by rw [chainBasis_inner,hx])
  intro t
  dsimp only
  have hz : (Moreau.proximal (C.epigraph hk ell hell) (Trajectory.orbit n steps (Moreau.gradient (C.epigraph hk ell hell)) x t)).ofLp.1 0=0 := by
    simpa only [chainBasis_inner] using (h t).2.1
  have hg : (Moreau.gradient (C.epigraph hk ell hell) (Trajectory.orbit n steps (Moreau.gradient (C.epigraph hk ell hell)) x t)).ofLp.1 0=0 := by
    simpa only [chainBasis_inner] using (h t).2.2
  rw [hz,hg,zero_sub,max_eq_right (neg_nonpos.mpr hZ),mul_zero]
  exact ⟨le_rfl,(C.epigraph hk ell hell).nonnegative _ (Moreau.minimizingPair_mem _ _),le_rfl,div_nonneg hc hD.le⟩

end
end SilverAudit.Glue.Chain
