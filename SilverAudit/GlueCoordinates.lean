-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.AffinePotentials
import SilverAudit.ArcLocalLemma

namespace SilverAudit.Glue
open Set
noncomputable section
set_option maxHeartbeats 800000
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

abbrev Space (k : ℕ) (F : Type*) := WithLp 2 (EuclideanSpace ℝ (Fin (k+1)) × F)

def pairLinear (k : ℕ) (i : Fin k) : Space k F →ₗ[ℝ] Arc.Plane where
  toFun x := Arc.vec (x.ofLp.1 i.castSucc) (x.ofLp.1 i.succ)
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    ext j
    fin_cases j <;> simp [Arc.vec,WithLp.ofLp_add,PiLp.add_apply]
  map_smul' a x := by
    apply WithLp.ofLp_injective 2
    ext j
    fin_cases j <;> simp [Arc.vec,WithLp.ofLp_smul,PiLp.smul_apply]

def pairMap (k : ℕ) (i : Fin k) : Space k F →L[ℝ] Arc.Plane := (pairLinear k i).toContinuousLinearMap

def tailLinear (k : ℕ) : Space k F →ₗ[ℝ] Moreau.SplitSpace F where
  toFun x := WithLp.toLp 2 (x.ofLp.1 (Fin.last k),x.ofLp.2)
  map_add' x y := by apply WithLp.ofLp_injective 2; simp [WithLp.ofLp_add,PiLp.add_apply]
  map_smul' a x := by apply WithLp.ofLp_injective 2; simp [WithLp.ofLp_smul,PiLp.smul_apply]

def tailMap (k : ℕ) : Space k F →L[ℝ] Moreau.SplitSpace F := (tailLinear k).toContinuousLinearMap

def chainBasis (k : ℕ) (j : Fin (k+1)) : Space k F := WithLp.toLp 2 (EuclideanSpace.single j 1,0)
def tailVector (k : ℕ) (v : F) : Space k F := WithLp.toLp 2 (0,v)

theorem chainBasis_inner (k : ℕ) (j : Fin (k+1)) (x : Space k F) :
    inner ℝ (chainBasis k j) x=x.ofLp.1 j := by
  change inner ℝ (EuclideanSpace.single j 1) x.ofLp.1+inner ℝ (0 : F) x.ofLp.2=_
  simp [EuclideanSpace.inner_single_left]

theorem tailVector_inner (k : ℕ) (v : F) (x : Space k F) :
    inner ℝ (tailVector k v) x=inner ℝ v x.ofLp.2 := by
  change inner ℝ (0 : EuclideanSpace ℝ (Fin (k+1))) x.ofLp.1+inner ℝ v x.ofLp.2=_
  simp

theorem pairMap_chainBasis (k : ℕ) (i : Fin k) (j : Fin (k+1)) :
    pairMap (F := F) k i (chainBasis k j)=Arc.vec (if i.castSucc=j then 1 else 0) (if i.succ=j then 1 else 0) := by
  apply WithLp.ofLp_injective 2
  ext t
  fin_cases t <;> simp [pairMap,pairLinear,chainBasis,Arc.vec,EuclideanSpace.single_apply,eq_comm]

theorem pairMap_tailVector (k : ℕ) (i : Fin k) (v : F) : pairMap k i (tailVector k v)=0 := by
  apply WithLp.ofLp_injective 2
  ext j
  fin_cases j <;> simp [pairMap,pairLinear,tailVector,Arc.vec]

theorem pairMap_adjoint_coordinate (k : ℕ) (i : Fin k) (g : Arc.Plane) (j : Fin (k+1)) :
    ((pairMap (F := F) k i).adjoint g).ofLp.1 j=
      (if i.castSucc=j then g 0 else 0)+(if i.succ=j then g 1 else 0) := by
  rw [← chainBasis_inner k j,ContinuousLinearMap.adjoint_inner_right,pairMap_chainBasis,Arc.inner_vec_left]
  split_ifs <;> ring

theorem pairMap_adjoint_tail (k : ℕ) (i : Fin k) (g : Arc.Plane) :
    ((pairMap (F := F) k i).adjoint g).ofLp.2=0 := by
  apply ext_inner_left ℝ
  intro v
  rw [← tailVector_inner k v,ContinuousLinearMap.adjoint_inner_right,pairMap_tailVector,inner_zero_left,inner_zero_right]

theorem tailMap_chainBasis (k : ℕ) (j : Fin (k+1)) :
    tailMap (F := F) k (chainBasis k j)=WithLp.toLp 2 (if Fin.last k=j then 1 else 0,(0 : F)) := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · simp [tailMap,tailLinear,chainBasis,EuclideanSpace.single_apply,eq_comm]
  · rfl

theorem tailMap_tailVector (k : ℕ) (v : F) : tailMap k (tailVector k v)=WithLp.toLp 2 (0,v) := rfl

theorem tailMap_adjoint_coordinate (k : ℕ) (g : Moreau.SplitSpace F) (j : Fin (k+1)) :
    ((tailMap (F := F) k).adjoint g).ofLp.1 j=if Fin.last k=j then g.ofLp.1 else 0 := by
  rw [← chainBasis_inner k j,ContinuousLinearMap.adjoint_inner_right,tailMap_chainBasis]
  change inner ℝ (if Fin.last k=j then (1 : ℝ) else 0) g.ofLp.1+inner ℝ (0 : F) g.ofLp.2=_
  split_ifs <;> simp

theorem tailMap_adjoint_tail (k : ℕ) (g : Moreau.SplitSpace F) :
    ((tailMap (F := F) k).adjoint g).ofLp.2=g.ofLp.2 := by
  apply ext_inner_left ℝ
  intro v
  rw [← tailVector_inner k v,ContinuousLinearMap.adjoint_inner_right,tailMap_tailVector]
  change inner ℝ (0 : ℝ) g.ofLp.1+inner ℝ v g.ofLp.2=inner ℝ v g.ofLp.2
  simp

end
end SilverAudit.Glue
