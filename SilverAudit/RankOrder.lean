-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CutFloor
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 1600000

@[ext] structure RankIndex (n : ℕ) where
  index : Fin n
  deriving Fintype

/-- A permutation ranks the actual positive parts in decreasing order and
orders equal values by their original chronological indices. -/
theorem exists_rank_order (n : ℕ) (h : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n),
      (∀ i j : Fin n, i ≤ j → max (h (σ j)) 0 ≤ max (h (σ i)) 0) ∧
      (∀ i j : Fin n, i ≤ j → max (h (σ i)) 0=max (h (σ j)) 0 → (σ i).val ≤ (σ j).val) := by
  classical
  let key : RankIndex n → ℝ ×ₗ ℕ := fun i => toLex (-max (h i.index) 0,i.index.val)
  have hinj : Function.Injective key := by
    intro i j heq
    apply RankIndex.ext
    apply Fin.ext
    exact congrArg (fun k : ℝ ×ₗ ℕ => (ofLex k).2) heq
  letI : LinearOrder (RankIndex n) := LinearOrder.lift' key hinj
  let e0 : RankIndex n ≃ Fin n := ⟨RankIndex.index,RankIndex.mk,(by intro i; cases i; rfl),(by intro i; rfl)⟩
  have hcard : Fintype.card (RankIndex n)=n := (Fintype.card_congr e0).trans (Fintype.card_fin n)
  let e : Fin n ≃o RankIndex n := Fintype.orderIsoFinOfCardEq (RankIndex n) (k := n) hcard
  let σ : Equiv.Perm (Fin n) := e.toEquiv.trans e0
  have hkey (i j : Fin n) (hij : i ≤ j) :
      -max (h (σ i)) 0 < -max (h (σ j)) 0 ∨
      -max (h (σ i)) 0 = -max (h (σ j)) 0 ∧ (σ i).val ≤ (σ j).val := by
    have ho : key (e i) ≤ key (e j) := e.monotone hij
    exact Prod.Lex.le_iff.mp ho
  refine ⟨σ,?_,?_⟩
  · intro i j hij
    rcases hkey i j hij with ho | ⟨ho,ht⟩ <;> linarith
  · intro i j hij heq
    rcases hkey i j hij with ho | ⟨ho,ht⟩
    · linarith
    · exact ht

/-- Choice is used only to pick the proved finite permutation. -/
def rankOrder (n : ℕ) (h : Fin n → ℝ) : Equiv.Perm (Fin n) := (exists_rank_order n h).choose

def rankedValue (n : ℕ) (h : Fin n → ℝ) (i : Fin n) : ℝ := max (h (rankOrder n h i)) 0

theorem rankedValue_nonnegative (n : ℕ) (h : Fin n → ℝ) (i : Fin n) : 0 ≤ rankedValue n h i := le_max_right _ _

theorem rankedValue_antitone (n : ℕ) (h : Fin n → ℝ) : Antitone (rankedValue n h) :=
  (exists_rank_order n h).choose_spec.1

theorem rankOrder_ties (n : ℕ) (h : Fin n → ℝ) (i j : Fin n) (hij : i ≤ j)
    (heq : rankedValue n h i=rankedValue n h j) :
    (rankOrder n h i).val ≤ (rankOrder n h j).val :=
  (exists_rank_order n h).choose_spec.2 i j hij heq

theorem rankedValue_sum (n : ℕ) (h : Fin n → ℝ) :
    (List.ofFn (rankedValue n h)).sum=SignedIntervals.positiveMass (List.ofFn h) := by
  simp only [SignedIntervals.positiveMass,List.map_ofFn,List.sum_ofFn,rankedValue]
  exact Equiv.sum_comp (rankOrder n h) (fun i => max (h i) 0)

end
end SilverAudit.Bands
