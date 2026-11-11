-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.FiniteOrbit
import SilverAudit.MoreauRestriction

namespace SilverAudit.Trajectory
open Set
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Data.rows {n : ℕ} (D : Data E n) : List (E × ℝ) :=
  List.ofFn (fun t => (D.g t,inner ℝ (D.g t) (D.z t)-D.d t))

theorem Data.rows_nonnegative {n : ℕ} (D : Data E n) : ∀ r ∈ D.rows, 0 ≤ r.2 := by
  intro r hr
  obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hr
  exact sub_nonneg.mpr (D.origin t)

theorem Data.rows_support {n : ℕ} (D : Data E n) (t : Fin (n+1)) :
    Moreau.Supports (Moreau.planeEpigraph D.rows D.rows_nonnegative) (D.z t) (D.d t) (D.g t) := by
  apply Moreau.active_plane_supports _ _ _ _ _ (D.nonnegative t)
  · exact List.mem_ofFn.mpr ⟨t,rfl⟩
  · intro r hr
    obtain ⟨s,rfl⟩ := List.mem_ofFn.mp hr
    have h := D.supports s t
    simp only [inner_sub_right] at h
    change inner ℝ (D.g s) (D.z t)-(inner ℝ (D.g s) (D.z s)-D.d s) ≤ D.d t
    linarith

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
theorem Data.rows_zero_negative_axis {n : ℕ} (D : Data (Moreau.SplitSpace F) n)
    (hg : ∀ t, 0 ≤ (D.g t).ofLp.1) (a : ℝ) (ha : a ≤ 0) :
    Moreau.planeMaximum D.rows (WithLp.toLp 2 (a,0))=0 := by
  apply le_antisymm _ (Moreau.planeMaximum_nonnegative _ _)
  apply (Moreau.planeMaximum_le _ _ _).mpr
  refine ⟨le_rfl,fun r hr => ?_⟩

  obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hr
  have h := D.origin t
  have hn := mul_nonpos_of_nonneg_of_nonpos (hg t) ha
  change inner ℝ (D.g t) (WithLp.toLp 2 (a,0))-(inner ℝ (D.g t) (D.z t)-D.d t) ≤ 0
  have he : inner ℝ (D.g t) (WithLp.toLp 2 (a,0))=(D.g t).ofLp.1*a := by
    change inner ℝ (D.g t).ofLp.1 a+inner ℝ (D.g t).ofLp.2 (0 : F)=_
    simp [mul_comm]
  rw [he]
  linarith

end
end SilverAudit.Trajectory
