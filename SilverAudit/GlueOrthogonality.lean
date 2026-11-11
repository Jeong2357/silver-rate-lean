-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GluePrefixComparison

namespace SilverAudit.Glue.Chain
open Set
noncomputable section
set_option maxHeartbeats 800000
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {k : ℕ} (C : Chain k F)

theorem prefixProjection_adjoint (q : Fin (k+1)) (p : EuclideanSpace ℝ (Fin q.val)) :
    C.prefixProjection q ((C.prefixProjection q).adjoint p)=p := by
  apply WithLp.ofLp_injective 2
  funext j
  change ((C.prefixProjection q).adjoint p).ofLp.1 ⟨j.val,by have := j.isLt; have := q.isLt; omega⟩=p j
  rw [prefixProjection,prefixMap_adjoint_coordinate,dif_pos j.isLt]

theorem prefixProjection_pair_adjoint (i : Fin k) (g : Arc.Plane) :
    C.prefixProjection i.castSucc ((pairMap (F := F) k i).adjoint g)=0 := by
  apply WithLp.ofLp_injective 2
  funext j
  change ((pairMap (F := F) k i).adjoint g).ofLp.1 ⟨j.val,by have := j.isLt; have := i.isLt; omega⟩=0
  rw [pairMap_adjoint_coordinate]
  have hn0 : i.castSucc ≠ (⟨j.val,by have := j.isLt; have := i.isLt; omega⟩ : Fin (k+1)) := by
    intro he
    have hh := congrArg Fin.val he
    simp only [Fin.val_castSucc,Fin.val_mk] at hh
    have hj : j.val < i.val := j.isLt
    change i.val=j.val at hh
    omega
  have hn1 : i.succ ≠ (⟨j.val,by have := j.isLt; have := i.isLt; omega⟩ : Fin (k+1)) := by
    intro he
    have hh := congrArg Fin.val he
    simp only [Fin.val_succ,Fin.val_mk] at hh
    have hj : j.val < i.val := j.isLt
    change i.val+1=j.val at hh
    omega
  rw [if_neg hn0,if_neg hn1,add_zero]

theorem pairMap_prefix_adjoint (i : Fin k) (p : EuclideanSpace ℝ (Fin i.val)) :
    pairMap (F := F) k i ((C.prefixProjection i.castSucc).adjoint p)=0 := by
  apply WithLp.ofLp_injective 2
  ext j
  fin_cases j <;>
    change ((C.prefixProjection i.castSucc).adjoint p).ofLp.1 _=0 <;>
    rw [prefixProjection,prefixMap_adjoint_coordinate,dif_neg (by simp)]

theorem pairMap_adjoint (i : Fin k) (g : Arc.Plane) :
    pairMap (F := F) k i ((pairMap (F := F) k i).adjoint g)=g := by
  have hne : i.castSucc ≠ i.succ := by
    intro he
    have hh := congrArg Fin.val he
    simp only [Fin.val_castSucc,Fin.val_succ] at hh
    omega
  apply WithLp.ofLp_injective 2
  ext j
  fin_cases j <;>
    change ((pairMap (F := F) k i).adjoint g).ofLp.1 _=g _ <;>
    simp only [pairMap_adjoint_coordinate,ite_true,if_neg hne,if_neg (Ne.symm hne),zero_add,add_zero] <;> rfl

theorem prefixProjection_tail_adjoint (g : Moreau.SplitSpace F) :
    C.prefixProjection (Fin.last k) ((tailMap (F := F) k).adjoint g)=0 := by
  apply WithLp.ofLp_injective 2
  funext j
  change ((tailMap (F := F) k).adjoint g).ofLp.1 ⟨j.val,by have := j.isLt; omega⟩=0
  rw [tailMap_adjoint_coordinate,if_neg]
  intro he
  have hh := congrArg Fin.val he
  simp only [Fin.val_last,Fin.val_mk] at hh
  have := j.isLt
  omega

theorem tailMap_prefix_adjoint (p : EuclideanSpace ℝ (Fin k)) :
    tailMap (F := F) k ((C.prefixProjection (Fin.last k)).adjoint p)=0 := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change ((C.prefixProjection (Fin.last k)).adjoint p).ofLp.1 (Fin.last k)=0
    rw [prefixProjection,prefixMap_adjoint_coordinate,dif_neg (by simp)]
  · exact prefixMap_adjoint_tail k k _ p

theorem tailMap_adjoint (g : Moreau.SplitSpace F) :
    tailMap (F := F) k ((tailMap (F := F) k).adjoint g)=g := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change ((tailMap (F := F) k).adjoint g).ofLp.1 (Fin.last k)=g.ofLp.1
    rw [tailMap_adjoint_coordinate,if_pos rfl]
  · exact tailMap_adjoint_tail k g

end
end SilverAudit.Glue.Chain
