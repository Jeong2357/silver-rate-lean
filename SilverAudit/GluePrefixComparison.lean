-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GluePotentials

namespace SilverAudit.Glue.Chain
open Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 800000
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {k : ℕ} (C : Chain k F)

def prefixProjection (_C : Chain k F) (q : Fin (k+1)) : Space k F →L[ℝ] EuclideanSpace ℝ (Fin q.val) :=
  prefixMap k q.val (by omega)

theorem completePrefix_left (q : Fin (k+1)) (w : EuclideanSpace ℝ (Fin q.val))
    (j : Fin (k+1)) (hj : j.val < q.val) :
    (C.completePrefix q w).ofLp.1 j=w ⟨j.val,hj⟩ := by
  change (if h : j.val < q.val then w ⟨j.val,h⟩ else if j=q then C.B q else 0)=_
  rw [dif_pos hj]

theorem completePrefix_boundary (q : Fin (k+1)) (w : EuclideanSpace ℝ (Fin q.val)) :
    (C.completePrefix q w).ofLp.1 q=C.B q := by simp [completePrefix]

theorem completePrefix_right (q : Fin (k+1)) (w : EuclideanSpace ℝ (Fin q.val))
    (j : Fin (k+1)) (hj : q.val < j.val) : (C.completePrefix q w).ofLp.1 j=0 := by
  have hne : j ≠ q := by intro he; subst j; omega
  change (if h : j.val < q.val then w ⟨j.val,h⟩ else if j=q then C.B q else 0)=0
  rw [dif_neg (by omega),if_neg hne]

theorem completePrefix_tail (q : Fin (k+1)) (w : EuclideanSpace ℝ (Fin q.val)) :
    (C.completePrefix q w).ofLp.2=0 := rfl

theorem completePrefix_term_zero (q : Fin (k+1)) (w : EuclideanSpace ℝ (Fin q.val))
    (i : Fin k) (hi : q.val ≤ i.val) : C.term i (C.completePrefix q w)=0 := by
  apply C.term_zero_of_coordinates
  · by_cases h : i.val=q.val
    · have he : i.castSucc=q := Fin.ext h
      rw [he,C.completePrefix_boundary]
    · rw [C.completePrefix_right q w i.castSucc (by simpa using lt_of_le_of_ne hi (Ne.symm h))]
      exact C.shift_nonnegative _
  · rw [C.completePrefix_right q w i.succ (by simp only [Fin.val_succ]; omega)]

theorem completePrefix_tailTerm_zero (q : Fin (k+1)) (w : EuclideanSpace ℝ (Fin q.val)) :
    C.tailTerm (C.completePrefix q w)=0 := by
  apply C.tailTerm_zero_of_coordinates _ _ (C.completePrefix_tail q w)
  by_cases h : q=Fin.last k
  · subst q
    rw [C.completePrefix_boundary]
  · rw [C.completePrefix_right q w (Fin.last k) (by
      have hne : q.val ≠ k := by intro he; apply h; exact Fin.ext he
      have hlt := q.isLt
      simp only [Fin.val_last]
      omega)]
    exact C.shift_nonnegative _

theorem prefixPotential_zero (q : Fin (k+1)) : C.prefixPotential q 0=0 := by
  have hc (j : Fin (k+1)) : 0 ≤ (C.completePrefix q 0).ofLp.1 j ∧
      (C.completePrefix q 0).ofLp.1 j ≤ C.B j := by
    by_cases hj : j.val < q.val
    · rw [C.completePrefix_left q 0 j hj]
      simpa using C.shift_nonnegative j
    · by_cases he : j=q
      · subst j
        rw [C.completePrefix_boundary]
        exact ⟨C.shift_nonnegative q,le_rfl⟩
      · have hne : j.val ≠ q.val := by intro h; apply he; exact Fin.ext h
        rw [C.completePrefix_right q 0 j (by omega)]
        exact ⟨le_rfl,C.shift_nonnegative j⟩
  change (∑ i : Fin k, C.term i (C.completePrefix q 0))+C.tailTerm (C.completePrefix q 0)=0
  rw [Finset.sum_eq_zero (fun i _ => C.term_zero_of_coordinates i _ (hc i.castSucc).2 (hc i.succ).1),
    C.completePrefix_tailTerm_zero,add_zero]

def prefixFiniteEpigraph (q : Fin (k+1)) : Moreau.Epigraph (EuclideanSpace ℝ (Fin q.val)) :=
  Moreau.finiteEpigraph (C.prefixPotential q) (C.prefixPotential_continuous q)
    (C.prefixPotential_convex q) (C.prefixPotential_nonnegative q) (C.prefixPotential_zero q)

theorem completePrefix_matches (q : Fin (k+1)) (x : Space k F) (j : Fin (k+1))
    (hj : j.val < q.val) :
    (C.completePrefix q (C.prefixProjection q x)).ofLp.1 j=x.ofLp.1 j := by
  rw [C.completePrefix_left q _ j hj]
  rfl

theorem prefix_term_lower (q : Fin (k+1)) (x : Space k F) (i : Fin k) (hi : i.val < q.val) :
    C.term i (C.completePrefix q (C.prefixProjection q x)) ≤ C.term i x := by
  rw [C.term_apply,C.term_apply,C.completePrefix_matches q x i.castSucc (by simpa using hi)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  by_cases hj : i.val+1 < q.val
  · rw [C.completePrefix_matches q x i.succ (by simpa using hj)]
  · have he : i.succ=q := Fin.ext (by simp only [Fin.val_succ]; omega)
    rw [he,C.completePrefix_boundary,← he,C.next_shift,mul_div_cancel_left₀ _ (C.positive _).ne']
    exact C.flat_lower i _ _

theorem prefix_term_equal (q : Fin (k+1)) (x : Space k F) (i : Fin k) (hi : i.val < q.val)
    (hx : C.B q ≤ x.ofLp.1 q) :
    C.term i (C.completePrefix q (C.prefixProjection q x))=C.term i x := by
  rw [C.term_apply,C.term_apply,C.completePrefix_matches q x i.castSucc (by simpa using hi)]
  congr 1
  by_cases hj : i.val+1 < q.val
  · rw [C.completePrefix_matches q x i.succ (by simpa using hj)]
  · have he : i.succ=q := Fin.ext (by simp only [Fin.val_succ]; omega)
    rw [he,C.completePrefix_boundary,← he,C.next_shift,mul_div_cancel_left₀ _ (C.positive _).ne']
    symm
    apply C.flat_equal
    apply (le_div_iff₀ (C.positive _)).mpr
    rw [mul_comm,← C.next_shift,he]
    exact hx

/-- The flat prefix is a lower bound for the actual sum, including an arbitrary
active block or the suffix. Every unused summand contributes nonnegative value. -/
theorem prefix_active_lower (i : Fin k) (x : Space k F) :
    C.prefixPotential i.castSucc (C.prefixProjection i.castSucc x)+C.term i x ≤ C.potential x := by
  have hterm (j : Fin k) : C.term j (C.completePrefix i.castSucc (C.prefixProjection i.castSucc x))+
      (if j=i then C.term i x else 0) ≤ C.term j x := by
    by_cases hj : j.val < i.val
    · have hne : j ≠ i := by intro he; subst j; omega
      rw [if_neg hne,add_zero]
      exact C.prefix_term_lower i.castSucc x j hj
    · rw [C.completePrefix_term_zero i.castSucc _ j (by simp only [Fin.val_castSucc]; omega),zero_add]
      split_ifs with he
      · subst j
        rfl
      · exact C.term_nonnegative j x
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) (fun j _ => hterm j)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hs
  change (∑ j : Fin k, C.term j (C.completePrefix i.castSucc (C.prefixProjection i.castSucc x)))+
    C.tailTerm (C.completePrefix i.castSucc (C.prefixProjection i.castSucc x))+C.term i x ≤ _
  rw [C.completePrefix_tailTerm_zero,add_zero]
  exact hs.trans (le_add_of_nonneg_right (C.tailTerm_nonnegative x))

theorem prefix_suffix_lower (x : Space k F) :
    C.prefixPotential (Fin.last k) (C.prefixProjection (Fin.last k) x)+C.tailTerm x ≤ C.potential x := by
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
    (fun j _ => C.prefix_term_lower (Fin.last k) x j j.isLt)
  change (∑ j : Fin k, C.term j (C.completePrefix (Fin.last k) (C.prefixProjection (Fin.last k) x)))+
    C.tailTerm (C.completePrefix (Fin.last k) (C.prefixProjection (Fin.last k) x))+C.tailTerm x ≤ _
  rw [C.completePrefix_tailTerm_zero,add_zero]
  exact add_le_add hs le_rfl

end
end SilverAudit.Glue.Chain
