-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GlueCoordinates

namespace SilverAudit.Glue
open Set
noncomputable section
set_option maxHeartbeats 800000
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def prefixLinear (k q : ℕ) (hq : q ≤ k+1) : Space k F →ₗ[ℝ] EuclideanSpace ℝ (Fin q) where
  toFun x := WithLp.toLp 2 (fun j => x.ofLp.1 ⟨j.val,lt_of_lt_of_le j.isLt hq⟩)
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    funext j
    simp [WithLp.ofLp_add,PiLp.add_apply]
  map_smul' a x := by
    apply WithLp.ofLp_injective 2
    funext j
    simp [WithLp.ofLp_smul,PiLp.smul_apply]

def prefixMap (k q : ℕ) (hq : q ≤ k+1) : Space k F →L[ℝ] EuclideanSpace ℝ (Fin q) :=
  (prefixLinear k q hq).toContinuousLinearMap

theorem prefixMap_chainBasis (k q : ℕ) (hq : q ≤ k+1) (j : Fin (k+1)) :
    prefixMap (F := F) k q hq (chainBasis k j)=
      if h : j.val < q then EuclideanSpace.single ⟨j.val,h⟩ 1 else 0 := by
  by_cases hj : j.val < q
  · rw [dif_pos hj]
    apply WithLp.ofLp_injective 2
    funext i
    simp [prefixMap,prefixLinear,chainBasis,EuclideanSpace.single_apply,Fin.ext_iff,eq_comm]
  · rw [dif_neg hj]
    apply WithLp.ofLp_injective 2
    funext i
    have hi : j.val ≠ i.val := by have := i.isLt; omega
    simp [prefixMap,prefixLinear,chainBasis,EuclideanSpace.single_apply,Fin.ext_iff,hi,Ne.symm hi]

theorem prefixMap_tailVector (k q : ℕ) (hq : q ≤ k+1) (v : F) :
    prefixMap k q hq (tailVector k v)=0 := by
  apply WithLp.ofLp_injective 2
  funext i
  simp [prefixMap,prefixLinear,tailVector]

theorem prefixMap_adjoint_coordinate (k q : ℕ) (hq : q ≤ k+1)
    (g : EuclideanSpace ℝ (Fin q)) (j : Fin (k+1)) :
    ((prefixMap (F := F) k q hq).adjoint g).ofLp.1 j=
      if h : j.val < q then g ⟨j.val,h⟩ else 0 := by
  rw [← chainBasis_inner k j,ContinuousLinearMap.adjoint_inner_right,prefixMap_chainBasis]
  split_ifs <;> simp [EuclideanSpace.inner_single_left]

theorem prefixMap_adjoint_tail (k q : ℕ) (hq : q ≤ k+1) (g : EuclideanSpace ℝ (Fin q)) :
    ((prefixMap (F := F) k q hq).adjoint g).ofLp.2=0 := by
  apply ext_inner_left ℝ
  intro v
  rw [← tailVector_inner k v,ContinuousLinearMap.adjoint_inner_right,prefixMap_tailVector,inner_zero_left,inner_zero_right]

theorem active_gradient_decomposition (k : ℕ) (i : Fin k) (x z : Space k F)
    (g : Arc.Plane)
    (hleft : (pairMap (F := F) k i) (x-z)=g)
    (hright : ∀ j : Fin (k+1), i.val+1 < j.val → (x-z).ofLp.1 j=0)
    (htail : (x-z).ofLp.2=0) :
    x-z=(prefixMap (F := F) k i.val (by omega)).adjoint ((prefixMap (F := F) k i.val (by omega)) (x-z))+
      (pairMap (F := F) k i).adjoint g := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · apply WithLp.ofLp_injective 2
    funext j
    change (x-z).ofLp.1 j=(((prefixMap (F := F) k i.val (by omega)).adjoint
      ((prefixMap (F := F) k i.val (by omega)) (x-z)))+((pairMap (F := F) k i).adjoint g)).ofLp.1 j
    simp only [WithLp.ofLp_add,Prod.fst_add,PiLp.add_apply,prefixMap_adjoint_coordinate,pairMap_adjoint_coordinate]
    by_cases hj : j.val < i.val
    · rw [dif_pos hj,if_neg (by intro he; have hh := congrArg Fin.val he; simp only [Fin.val_castSucc,Fin.val_succ] at hh; omega),if_neg (by intro he; have hh := congrArg Fin.val he; simp only [Fin.val_castSucc,Fin.val_succ] at hh; omega)]
      simp only [add_zero]
      rfl
    · rw [dif_neg hj]
      by_cases hji : j=i.castSucc
      · subst j
        simp only [ite_true,if_neg (show i.succ ≠ i.castSucc by intro he; have hh := congrArg Fin.val he; simp only [Fin.val_castSucc,Fin.val_succ] at hh; omega),zero_add,add_zero]
        have hh := congrArg (fun v : Arc.Plane => v 0) hleft
        exact hh
      · by_cases hjs : j=i.succ
        · subst j
          simp only [if_neg (Ne.symm hji),ite_true,zero_add]
          have hh := congrArg (fun v : Arc.Plane => v 1) hleft
          exact hh
        · rw [if_neg (Ne.symm hji),if_neg (Ne.symm hjs),zero_add,add_zero]
          have hj0 : j.val ≠ i.val := by
            intro hh
            apply hji
            exact Fin.ext hh
          have hj1 : j.val ≠ i.val+1 := by
            intro hh
            apply hjs
            exact Fin.ext hh
          exact hright j (by omega)
  · change (x-z).ofLp.2=(((prefixMap (F := F) k i.val (by omega)).adjoint
      ((prefixMap (F := F) k i.val (by omega)) (x-z)))+((pairMap (F := F) k i).adjoint g)).ofLp.2
    rw [WithLp.ofLp_add]
    change (x-z).ofLp.2=(((prefixMap (F := F) k i.val (by omega)).adjoint
      ((prefixMap (F := F) k i.val (by omega)) (x-z))).ofLp.2)+((pairMap (F := F) k i).adjoint g).ofLp.2
    rw [prefixMap_adjoint_tail,pairMap_adjoint_tail,zero_add,htail]

end
end SilverAudit.Glue
