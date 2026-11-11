-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GluePrefixComparison

namespace SilverAudit.Glue
open Set
noncomputable section
set_option maxHeartbeats 800000
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def heightConstraint (k : ℕ) (hk : 1 ≤ k) (ell : ℝ) : Set (Space k F) :=
  {x | ell ≤ x.ofLp.1 ⟨1,by omega⟩}
def prefixHeightConstraint (q : ℕ) (ell : ℝ) : Set (EuclideanSpace ℝ (Fin q)) :=
  if h : 2 ≤ q then {x | ell ≤ x ⟨1,by omega⟩} else univ

theorem heightConstraint_closed (k : ℕ) (hk : 1 ≤ k) (ell : ℝ) :
    IsClosed (heightConstraint (F := F) k hk ell) := by
  apply isClosed_le continuous_const
  fun_prop

theorem heightConstraint_convex (k : ℕ) (hk : 1 ≤ k) (ell : ℝ) :
    Convex ℝ (heightConstraint (F := F) k hk ell) := by
  intro x hx y hy a b ha hb hab
  change ell ≤ a*x.ofLp.1 ⟨1,by omega⟩+b*y.ofLp.1 ⟨1,by omega⟩
  change ell ≤ x.ofLp.1 ⟨1,by omega⟩ at hx
  change ell ≤ y.ofLp.1 ⟨1,by omega⟩ at hy
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hx),mul_nonneg hb (sub_nonneg.mpr hy),
    congrArg (fun t : ℝ => t*ell) hab]

theorem prefixHeightConstraint_closed (q : ℕ) (ell : ℝ) : IsClosed (prefixHeightConstraint q ell) := by
  unfold prefixHeightConstraint
  split_ifs
  · apply isClosed_le continuous_const
    fun_prop
  · exact isClosed_univ

theorem prefixHeightConstraint_convex (q : ℕ) (ell : ℝ) : Convex ℝ (prefixHeightConstraint q ell) := by
  unfold prefixHeightConstraint
  split_ifs with h
  · intro x hx y hy a b ha hb hab
    change ell ≤ a*x ⟨1,by omega⟩+b*y ⟨1,by omega⟩
    change ell ≤ x ⟨1,by omega⟩ at hx
    change ell ≤ y ⟨1,by omega⟩ at hy
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hx),mul_nonneg hb (sub_nonneg.mpr hy),
      congrArg (fun t : ℝ => t*ell) hab]
  · exact convex_univ

theorem prefixHeightConstraint_zero (q : ℕ) (ell : ℝ) (hell : ell ≤ 0) :
    (0 : EuclideanSpace ℝ (Fin q)) ∈ prefixHeightConstraint q ell := by
  unfold prefixHeightConstraint
  split_ifs <;> simpa using hell

namespace Chain
variable {k : ℕ} (C : Chain k F)

def epigraph (hk : 1 ≤ k) (ell : ℝ) (hell : ell ≤ 0) : Moreau.Epigraph (Space k F) :=
  Moreau.restrict C.finiteEpigraph (heightConstraint k hk ell) (heightConstraint_closed k hk ell)
    (heightConstraint_convex k hk ell) (by simpa [heightConstraint] using hell)

def prefixEpigraph (q : Fin (k+1)) (ell : ℝ) (hell : ell ≤ 0) :
    Moreau.Epigraph (EuclideanSpace ℝ (Fin q.val)) :=
  Moreau.restrict (C.prefixFiniteEpigraph q) (prefixHeightConstraint q.val ell)
    (prefixHeightConstraint_closed q.val ell) (prefixHeightConstraint_convex q.val ell)
    (prefixHeightConstraint_zero q.val ell hell)

theorem projection_heightConstraint (hk : 1 ≤ k) (ell : ℝ) (q : Fin (k+1)) (x : Space k F)
    (hx : x ∈ heightConstraint k hk ell) : C.prefixProjection q x ∈ prefixHeightConstraint q.val ell := by
  unfold prefixHeightConstraint
  split_ifs with hq
  · exact hx
  · trivial

theorem completePrefix_heightConstraint (hk : 1 ≤ k) (ell : ℝ) (hell : ell ≤ 0)
    (q : Fin (k+1)) (w : EuclideanSpace ℝ (Fin q.val)) (hw : w ∈ prefixHeightConstraint q.val ell) :
    C.completePrefix q w ∈ heightConstraint k hk ell := by
  change ell ≤ (C.completePrefix q w).ofLp.1 ⟨1,by omega⟩
  by_cases hq : 2 ≤ q.val
  · rw [C.completePrefix_left q w ⟨1,by omega⟩ (by change 1 < q.val; omega)]
    simpa only [prefixHeightConstraint,dif_pos hq,mem_setOf_eq] using hw
  · by_cases h1 : q.val=1
    · have he : (⟨1,by omega⟩ : Fin (k+1))=q := Fin.ext h1.symm
      rw [he,C.completePrefix_boundary]
      exact hell.trans (C.shift_nonnegative q)
    · rw [C.completePrefix_right q w ⟨1,by omega⟩ (by change q.val < 1; omega)]
      exact hell

theorem prefix_minimum_height (q : Fin (k+1)) (ell : ℝ) (hell : ell ≤ 0)
    (x : EuclideanSpace ℝ (Fin q.val)) :
    (Moreau.minimizingPair (C.prefixEpigraph q ell hell) x).2=
      C.prefixPotential q (Moreau.proximal (C.prefixEpigraph q ell hell) x) := by
  let P := C.prefixEpigraph q ell hell
  have hm := Moreau.minimizingPair_mem P x
  have hs := Moreau.minimizingPair_supports P x
  have hp : (Moreau.proximal P x,C.prefixPotential q (Moreau.proximal P x)) ∈ P.carrier :=
    ⟨by change C.prefixPotential q (Moreau.proximal P x) ≤ C.prefixPotential q (Moreau.proximal P x); rfl,hm.2⟩
  have hb := hs.2 _ hp
  have hlo : C.prefixPotential q (Moreau.proximal P x) ≤ (Moreau.minimizingPair P x).2 := hm.1
  change (Moreau.minimizingPair P x).2+inner ℝ (Moreau.gradient P x)
    (Moreau.proximal P x-Moreau.proximal P x) ≤ C.prefixPotential q (Moreau.proximal P x) at hb
  rw [sub_self,inner_zero_right,add_zero] at hb
  exact le_antisymm hb hlo

end Chain
end
end SilverAudit.Glue
