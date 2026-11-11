-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GluePrefix

namespace SilverAudit.Glue
open Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 800000
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The function properties actually supplied by the local arc construction. -/
structure Chain (k : ℕ) (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] where
  A : Fin (k+1) → ℝ
  B : Fin (k+1) → ℝ
  positive : ∀ i, 0 < A i
  shift_nonnegative : ∀ i, 0 ≤ B i
  ψ : Fin k → Arc.Plane → ℝ
  continuous : ∀ i, Continuous (ψ i)
  convex : ∀ i, ConvexOn ℝ univ (ψ i)
  nonnegative : ∀ i x, 0 ≤ ψ i x
  zero_quadrant : ∀ i x, x 0 ≤ 0 → 0 ≤ x 1 → ψ i x=0
  τ : Fin k → ℝ
  next_shift : ∀ i, B i.succ=A i.castSucc*τ i
  flat_lower : ∀ i a b, ψ i (Arc.vec a (τ i)) ≤ ψ i (Arc.vec a b)
  flat_equal : ∀ i a b, τ i ≤ b → ψ i (Arc.vec a b)=ψ i (Arc.vec a (τ i))
  tail : Moreau.SplitSpace F → ℝ
  tail_continuous : Continuous tail
  tail_convex : ConvexOn ℝ univ tail
  tail_nonnegative : ∀ x, 0 ≤ tail x
  tail_zero : ∀ a, a ≤ 0 → tail (WithLp.toLp 2 (a,0))=0

namespace Chain
variable {k : ℕ} (C : Chain k F)

def term (i : Fin k) : Space k F → ℝ :=
  AffinePotentials.scaled (C.A i.castSucc) (pairMap k i) (Arc.vec (C.B i.castSucc) 0) (C.ψ i)
def tailTerm : Space k F → ℝ :=
  AffinePotentials.scaled (C.A (Fin.last k)) (tailMap k)
    (WithLp.toLp 2 (C.B (Fin.last k),0)) C.tail
def potential (x : Space k F) : ℝ := (∑ i : Fin k, C.term i x)+C.tailTerm x

theorem term_apply (i : Fin k) (x : Space k F) :
    C.term i x=(C.A i.castSucc)^2*C.ψ i
      (Arc.vec ((x.ofLp.1 i.castSucc-C.B i.castSucc)/C.A i.castSucc)
        (x.ofLp.1 i.succ/C.A i.castSucc)) := by
  unfold term AffinePotentials.scaled
  congr 2
  apply WithLp.ofLp_injective 2
  ext j
  fin_cases j <;> simp [term,AffinePotentials.scaled,pairMap,pairLinear,Arc.vec,div_eq_mul_inv,mul_comm]

theorem tailTerm_apply (x : Space k F) :
    C.tailTerm x=(C.A (Fin.last k))^2*C.tail
      (WithLp.toLp 2 ((x.ofLp.1 (Fin.last k)-C.B (Fin.last k))/C.A (Fin.last k),
        (C.A (Fin.last k))⁻¹ • x.ofLp.2)) := by
  unfold tailTerm AffinePotentials.scaled
  congr 2
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change (C.A (Fin.last k))⁻¹*(x.ofLp.1 (Fin.last k)-C.B (Fin.last k))=_
    rw [div_eq_mul_inv,mul_comm]
  · simp [tailMap,tailLinear]

theorem term_continuous (i : Fin k) : Continuous (C.term i) :=
  AffinePotentials.scaled_continuous _ _ _ _ (C.continuous i)
theorem term_convex (i : Fin k) : ConvexOn ℝ univ (C.term i) :=
  AffinePotentials.scaled_convex _ _ _ _ (C.convex i)
theorem term_nonnegative (i : Fin k) (x : Space k F) : 0 ≤ C.term i x :=
  AffinePotentials.scaled_nonnegative _ _ _ _ (C.nonnegative i) x
theorem tailTerm_continuous : Continuous C.tailTerm :=
  AffinePotentials.scaled_continuous _ _ _ _ C.tail_continuous
theorem tailTerm_convex : ConvexOn ℝ univ C.tailTerm :=
  AffinePotentials.scaled_convex _ _ _ _ C.tail_convex
theorem tailTerm_nonnegative (x : Space k F) : 0 ≤ C.tailTerm x :=
  AffinePotentials.scaled_nonnegative _ _ _ _ C.tail_nonnegative x

theorem term_zero_of_coordinates (i : Fin k) (x : Space k F)
    (hx : x.ofLp.1 i.castSucc ≤ C.B i.castSucc) (hy : 0 ≤ x.ofLp.1 i.succ) : C.term i x=0 := by
  rw [term_apply,C.zero_quadrant i _ (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (C.positive _).le)
    (div_nonneg hy (C.positive _).le),mul_zero]

theorem tailTerm_zero_of_coordinates (x : Space k F)
    (hx : x.ofLp.1 (Fin.last k) ≤ C.B (Fin.last k)) (hy : x.ofLp.2=0) : C.tailTerm x=0 := by
  rw [tailTerm_apply,hy,smul_zero,C.tail_zero _ (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hx) (C.positive _).le),mul_zero]

theorem potential_continuous : Continuous C.potential :=
  (continuous_finset_sum _ (fun i _ => C.term_continuous i)).add C.tailTerm_continuous

theorem potential_convex : ConvexOn ℝ univ C.potential := by
  refine ⟨convex_univ,fun x hx y hy a b ha hb hab => ?_⟩
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
    (fun i _ => (C.term_convex i).2 hx hy ha hb hab)
  have ht := C.tailTerm_convex.2 hx hy ha hb hab
  change (∑ i : Fin k, C.term i (a • x+b • y))+C.tailTerm (a • x+b • y) ≤ _
  have h := add_le_add hs ht
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,smul_eq_mul] at h
  dsimp only [smul_eq_mul,potential]
  nlinarith [h]

theorem potential_nonnegative (x : Space k F) : 0 ≤ C.potential x :=
  add_nonneg (Finset.sum_nonneg (fun i _ => C.term_nonnegative i x)) (C.tailTerm_nonnegative x)

theorem potential_zero : C.potential 0=0 := by
  unfold potential
  have hz (i : Fin k) : C.term i 0=0 :=
    C.term_zero_of_coordinates i 0 (by simpa using C.shift_nonnegative i.castSucc) (by simp)
  rw [Finset.sum_eq_zero (fun i _ => hz i),C.tailTerm_zero_of_coordinates 0
    (by simpa using C.shift_nonnegative (Fin.last k)) (by simp),add_zero]

def finiteEpigraph : Moreau.Epigraph (Space k F) := Moreau.finiteEpigraph C.potential
  C.potential_continuous C.potential_convex C.potential_nonnegative C.potential_zero

/-- Completing a prefix at its flat boundary gives its finite convex potential. -/
def completePrefix (q : Fin (k+1)) (w : EuclideanSpace ℝ (Fin q.val)) : Space k F :=
  WithLp.toLp 2 (WithLp.toLp 2 (fun j => if h : j.val < q.val then w ⟨j.val,h⟩
    else if j=q then C.B q else 0),0)

def prefixPotential (q : Fin (k+1)) (w : EuclideanSpace ℝ (Fin q.val)) : ℝ :=
  C.potential (C.completePrefix q w)

theorem completePrefix_affine (q : Fin (k+1)) (x y : EuclideanSpace ℝ (Fin q.val))
    (a b : ℝ) (hab : a+b=1) :
    C.completePrefix q (a • x+b • y)=a • C.completePrefix q x+b • C.completePrefix q y := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · apply WithLp.ofLp_injective 2
    funext j
    change (if h : j.val < q.val then (a • x+b • y) ⟨j.val,h⟩ else if j=q then C.B q else 0)=
      a*(if h : j.val < q.val then x ⟨j.val,h⟩ else if j=q then C.B q else 0)+
      b*(if h : j.val < q.val then y ⟨j.val,h⟩ else if j=q then C.B q else 0)
    split_ifs <;> (try dsimp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]) <;> nlinarith [congrArg (fun t : ℝ => t*C.B q) hab]
  · simp [completePrefix]

theorem completePrefix_continuous (q : Fin (k+1)) : Continuous (C.completePrefix q) := by
  apply (WithLp.prod_continuous_toLp 2 _ _).comp
  apply Continuous.prodMk _ continuous_const
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro j
  by_cases hj : j.val < q.val
  · simpa only [dif_pos hj] using (PiLp.continuous_apply 2 (fun _ : Fin q.val => ℝ) ⟨j.val,hj⟩)
  · simp only [dif_neg hj]
    exact continuous_const

theorem prefixPotential_continuous (q : Fin (k+1)) : Continuous (C.prefixPotential q) :=
  C.potential_continuous.comp (C.completePrefix_continuous q)

theorem prefixPotential_convex (q : Fin (k+1)) : ConvexOn ℝ univ (C.prefixPotential q) := by
  refine ⟨convex_univ,fun x hx y hy a b ha hb hab => ?_⟩
  unfold prefixPotential
  rw [completePrefix_affine _ _ _ _ _ _ hab]
  exact C.potential_convex.2 (mem_univ _) (mem_univ _) ha hb hab

theorem prefixPotential_nonnegative (q : Fin (k+1)) (w : EuclideanSpace ℝ (Fin q.val)) :
    0 ≤ C.prefixPotential q w := C.potential_nonnegative _

end Chain
end
end SilverAudit.Glue
