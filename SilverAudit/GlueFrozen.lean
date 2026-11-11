-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GlueConstruction
import SilverAudit.MoreauUnitFreeze

namespace SilverAudit.Glue
open Set
noncomputable section
set_option maxHeartbeats 800000
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {k : ℕ}

theorem chainBasis_zero_norm_sq : ‖chainBasis (F := F) k 0‖^2=1 := by
  rw [← real_inner_self_eq_norm_sq,chainBasis_inner]
  simp [chainBasis,EuclideanSpace.single_apply]

theorem erase_chain_coordinate (x : Space k F) (j : Fin (k+1)) :
    (Moreau.coordinateErase (chainBasis k 0) x).ofLp.1 j=if j=0 then 0 else x.ofLp.1 j := by
  rw [Moreau.coordinateErase,chainBasis_inner]
  change x.ofLp.1 j-x.ofLp.1 0*(EuclideanSpace.single 0 1) j=_
  simp only [EuclideanSpace.single_apply]
  split_ifs with he
  · subst j
    ring
  · ring

theorem erase_chain_tail (x : Space k F) :
    (Moreau.coordinateErase (chainBasis k 0) x).ofLp.2=x.ofLp.2 := by
  change x.ofLp.2-inner ℝ (chainBasis k 0) x • (0 : F)=x.ofLp.2
  simp

theorem erase_pair_other (i : Fin k) (hi : 0 < i.val) (x : Space k F) :
    pairMap k i (Moreau.coordinateErase (chainBasis k 0) x)=pairMap k i x := by
  apply WithLp.ofLp_injective 2
  ext j
  have hn0 : i.castSucc ≠ (0 : Fin (k+1)) := by intro he; have hh := congrArg Fin.val he; change i.val=0 at hh; omega
  have hn1 : i.succ ≠ (0 : Fin (k+1)) := by intro he; have hh := congrArg Fin.val he; change i.val+1=0 at hh; omega
  fin_cases j <;> change (Moreau.coordinateErase (chainBasis k 0) x).ofLp.1 _=x.ofLp.1 _ <;>
    rw [erase_chain_coordinate,if_neg (by assumption)]

theorem erase_tailMap (hk : 1 ≤ k) (x : Space k F) :
    tailMap k (Moreau.coordinateErase (chainBasis k 0) x)=tailMap k x := by
  have hn : (Fin.last k : Fin (k+1)) ≠ 0 := by intro he; have hh := congrArg Fin.val he; change k=0 at hh; omega
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change (Moreau.coordinateErase (chainBasis k 0) x).ofLp.1 (Fin.last k)=x.ofLp.1 (Fin.last k)
    rw [erase_chain_coordinate,if_neg hn]
  · exact erase_chain_tail x

namespace Chain
variable (C : Chain k F)

theorem erases_first (hk : 1 ≤ k) (ell : ℝ) (hell : ell ≤ 0)
    (hA : C.A 0=1) (hB : C.B 0=0)
    (hzero : ∀ y, ell ≤ y → C.ψ ⟨0,by omega⟩ (Arc.vec 0 y)=0) :
    ∀ p ∈ (C.epigraph hk ell hell).carrier,
      (Moreau.coordinateErase (chainBasis k 0) p.1,p.2) ∈ (C.epigraph hk ell hell).carrier := by
  intro p hp
  let e := Moreau.coordinateErase (chainBasis k 0) p.1
  let first : Fin k := ⟨0,by omega⟩
  have hfirst0 : first.castSucc=(0 : Fin (k+1)) := Fin.ext rfl
  have hfirst1 : first.succ=(⟨1,by omega⟩ : Fin (k+1)) := Fin.ext rfl
  have hn1 : (⟨1,by omega⟩ : Fin (k+1)) ≠ 0 := by intro he; have hh := congrArg Fin.val he; change 1=0 at hh; omega
  have hK : e ∈ heightConstraint k hk ell := by
    change ell ≤ (Moreau.coordinateErase (chainBasis k 0) p.1).ofLp.1 ⟨1,by omega⟩
    rw [erase_chain_coordinate,if_neg hn1]
    exact hp.2.1
  have hfirst : C.term first e=0 := by
    rw [C.term_apply,hfirst0,hfirst1,hA,hB]
    change 1^2*C.ψ first (Arc.vec ((e.ofLp.1 0-0)/1) (e.ofLp.1 ⟨1,by omega⟩/1))=0
    have he0 : e.ofLp.1 0=0 := by change (Moreau.coordinateErase (chainBasis k 0) p.1).ofLp.1 0=0; rw [erase_chain_coordinate,if_pos rfl]
    have he1 : e.ofLp.1 ⟨1,by omega⟩=p.1.ofLp.1 ⟨1,by omega⟩ :=
      (erase_chain_coordinate p.1 _).trans (if_neg hn1)
    rw [he0,he1,sub_zero,div_one,div_one,one_pow,one_mul]
    exact hzero _ hp.2.1
  have hterms (i : Fin k) : C.term i e ≤ C.term i p.1 := by
    by_cases hi : i=first
    · subst i
      rw [hfirst]
      exact C.term_nonnegative _ _
    · have hv : 0 < i.val := by
        have hn : i.val ≠ 0 := by intro he; apply hi; exact Fin.ext he
        omega
      have he := erase_pair_other i hv p.1
      unfold term AffinePotentials.scaled
      rw [he]
  have ht : C.tailTerm e=C.tailTerm p.1 := by unfold tailTerm AffinePotentials.scaled; rw [erase_tailMap hk]
  have hpot : C.potential e ≤ C.potential p.1 := by
    unfold potential
    rw [ht]
    exact add_le_add (Finset.sum_le_sum (fun i _ => hterms i)) le_rfl
  refine ⟨?_,hK,mem_univ _⟩
  exact hpot.trans hp.1

theorem first_coordinate_frozen (hk : 1 ≤ k) (ell : ℝ) (hell : ell ≤ 0)
    (hA : C.A 0=1) (hB : C.B 0=0)
    (hzero : ∀ y, ell ≤ y → C.ψ ⟨0,by omega⟩ (Arc.vec 0 y)=0)
    (x : Space k F) (hx : x.ofLp.1 0=0) :
    (Moreau.proximal (C.epigraph hk ell hell) x).ofLp.1 0=0 ∧
    (Moreau.gradient (C.epigraph hk ell hell) x).ofLp.1 0=0 := by
  have h := Moreau.unit_coordinate_frozen (C.epigraph hk ell hell) (chainBasis k 0)
    chainBasis_zero_norm_sq (C.erases_first hk ell hell hA hB hzero) x (by rw [chainBasis_inner,hx])
  simpa only [chainBasis_inner] using h

end Chain
end
end SilverAudit.Glue
