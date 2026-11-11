-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GlueConstraints
import SilverAudit.GlueOrthogonality

namespace SilverAudit.Glue.Chain
open Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 800000
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {k : ℕ} (C : Chain k F)

theorem inactive_term_zero (i j : Fin k) (hij : i.val < j.val) (z : Space k F)
    (hnext : z.ofLp.1 i.succ ≤ C.B i.succ)
    (hzero : ∀ t : Fin (k+1), i.val+1 < t.val → z.ofLp.1 t=0) : C.term j z=0 := by
  apply C.term_zero_of_coordinates
  · by_cases he : j.val=i.val+1
    · have hh : j.castSucc=i.succ := Fin.ext he
      rw [hh]
      exact hnext
    · rw [hzero j.castSucc (by simp only [Fin.val_castSucc]; omega)]
      exact C.shift_nonnegative _
  · rw [hzero j.succ (by simp only [Fin.val_succ]; omega)]

theorem inactive_tail_zero (i : Fin k) (z : Space k F)
    (hnext : z.ofLp.1 i.succ ≤ C.B i.succ)
    (hzero : ∀ t : Fin (k+1), i.val+1 < t.val → z.ofLp.1 t=0)
    (htail : z.ofLp.2=0) : C.tailTerm z=0 := by
  apply C.tailTerm_zero_of_coordinates z _ htail
  by_cases he : i.val+1=k
  · have hh : i.succ=Fin.last k := Fin.ext he
    rw [← hh]
    exact hnext
  · rw [hzero (Fin.last k) (by simp only [Fin.val_last]; have := i.isLt; omega)]
    exact C.shift_nonnegative _

theorem prefix_active_value (i : Fin k) (z : Space k F)
    (hfirst : C.B i.castSucc ≤ z.ofLp.1 i.castSucc)
    (hnext : z.ofLp.1 i.succ ≤ C.B i.succ)
    (hzero : ∀ t : Fin (k+1), i.val+1 < t.val → z.ofLp.1 t=0)
    (htail : z.ofLp.2=0) :
    C.potential z=C.prefixPotential i.castSucc (C.prefixProjection i.castSucc z)+C.term i z := by
  have hs (j : Fin k) : C.term j z=
      C.term j (C.completePrefix i.castSucc (C.prefixProjection i.castSucc z))+
        (if j=i then C.term i z else 0) := by
    by_cases hj : j.val < i.val
    · have hne : j ≠ i := by intro he; subst j; omega
      rw [if_neg hne,add_zero]
      exact (C.prefix_term_equal i.castSucc z j hj hfirst).symm
    · rw [C.completePrefix_term_zero i.castSucc _ j (by simp only [Fin.val_castSucc]; omega),zero_add]
      split_ifs with he
      · subst j
        rfl
      · have hij : i.val < j.val := by
          have hne : j.val ≠ i.val := by intro hh; apply he; exact Fin.ext hh
          omega
        exact C.inactive_term_zero i j hij z hnext hzero
  unfold prefixPotential potential
  rw [Finset.sum_congr rfl (fun j _ => hs j),Finset.sum_add_distrib,
    Finset.sum_ite_eq',if_pos (Finset.mem_univ i),C.inactive_tail_zero i z hnext hzero htail,
    C.completePrefix_tailTerm_zero,add_zero,add_zero]

theorem prefix_suffix_value (z : Space k F) (hfirst : C.B (Fin.last k) ≤ z.ofLp.1 (Fin.last k)) :
    C.potential z=C.prefixPotential (Fin.last k) (C.prefixProjection (Fin.last k) z)+C.tailTerm z := by
  unfold prefixPotential potential
  rw [C.completePrefix_tailTerm_zero,add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact (C.prefix_term_equal (Fin.last k) z j j.isLt hfirst).symm

/-- A candidate proximal point, formed from the genuine prefix minimizer and
an active block supporting vector. -/
def activeCandidate (i : Fin k) (x : Space k F) (p : EuclideanSpace ℝ (Fin i.castSucc.val))
    (g : Arc.Plane) : Space k F :=
  x-(C.prefixProjection i.castSucc).adjoint (C.prefixProjection i.castSucc x-p)-
    (pairMap k i).adjoint g

theorem activeCandidate_prefix (i : Fin k) (x : Space k F) (p : EuclideanSpace ℝ (Fin i.castSucc.val))
    (g : Arc.Plane) : C.prefixProjection i.castSucc (C.activeCandidate i x p g)=p := by
  rw [activeCandidate,map_sub,map_sub,C.prefixProjection_adjoint,C.prefixProjection_pair_adjoint,sub_zero]
  abel

theorem activeCandidate_pair (i : Fin k) (x : Space k F) (p : EuclideanSpace ℝ (Fin i.castSucc.val))
    (g : Arc.Plane) : pairMap k i (C.activeCandidate i x p g)=pairMap k i x-g := by
  rw [activeCandidate,map_sub,map_sub,C.pairMap_prefix_adjoint,pairMap_adjoint,sub_zero]

theorem activeCandidate_right (i : Fin k) (x : Space k F) (p : EuclideanSpace ℝ (Fin i.castSucc.val))
    (g : Arc.Plane) (j : Fin (k+1)) (hj : i.val+1 < j.val) :
    (C.activeCandidate i x p g).ofLp.1 j=x.ofLp.1 j := by
  change x.ofLp.1 j-((C.prefixProjection i.castSucc).adjoint (C.prefixProjection i.castSucc x-p)).ofLp.1 j-
    ((pairMap (F := F) k i).adjoint g).ofLp.1 j=x.ofLp.1 j
  rw [prefixProjection,prefixMap_adjoint_coordinate,dif_neg (by simp only [Fin.val_castSucc]; omega),
    pairMap_adjoint_coordinate]
  have hn0 : i.castSucc ≠ j := by intro he; have hh := congrArg Fin.val he; change i.val=j.val at hh; omega
  have hn1 : i.succ ≠ j := by intro he; have hh := congrArg Fin.val he; change i.val+1=j.val at hh; omega
  rw [if_neg hn0,if_neg hn1,add_zero,sub_zero,sub_zero]

theorem activeCandidate_tail (i : Fin k) (x : Space k F) (p : EuclideanSpace ℝ (Fin i.castSucc.val))
    (g : Arc.Plane) : (C.activeCandidate i x p g).ofLp.2=x.ofLp.2 := by
  change x.ofLp.2-((C.prefixProjection i.castSucc).adjoint (C.prefixProjection i.castSucc x-p)).ofLp.2-
    ((pairMap (F := F) k i).adjoint g).ofLp.2=x.ofLp.2
  rw [prefixProjection,prefixMap_adjoint_tail,pairMap_adjoint_tail,sub_zero,sub_zero]

def suffixCandidate (x : Space k F) (p : EuclideanSpace ℝ (Fin (Fin.last k).val)) (g : Moreau.SplitSpace F) : Space k F :=
  x-(C.prefixProjection (Fin.last k)).adjoint (C.prefixProjection (Fin.last k) x-p)-
    (tailMap k).adjoint g

theorem suffixCandidate_prefix (x : Space k F) (p : EuclideanSpace ℝ (Fin (Fin.last k).val)) (g : Moreau.SplitSpace F) :
    C.prefixProjection (Fin.last k) (C.suffixCandidate x p g)=p := by
  rw [suffixCandidate,map_sub,map_sub,C.prefixProjection_adjoint,C.prefixProjection_tail_adjoint,sub_zero]
  abel

theorem suffixCandidate_tail (x : Space k F) (p : EuclideanSpace ℝ (Fin (Fin.last k).val)) (g : Moreau.SplitSpace F) :
    tailMap k (C.suffixCandidate x p g)=tailMap k x-g := by
  rw [suffixCandidate,map_sub,map_sub,C.tailMap_prefix_adjoint,tailMap_adjoint,sub_zero]

end
end SilverAudit.Glue.Chain
