-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ArcDomainLemma
import SilverAudit.FiniteInterpolation

namespace SilverAudit.Arc
open Set
noncomputable section
set_option maxHeartbeats 800000

def reflect : Plane →ₗ[ℝ] Plane where
  toFun v := vec (v 0) (-v 1)
  map_add' v w := by apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [vec,PiLp.add_apply] <;> ring
  map_smul' a v := by apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [vec,PiLp.smul_apply]

theorem reflect_inner (v w : Plane) : inner ℝ (reflect v) (reflect w)=inner ℝ v w := by
  rw [inner_coordinates,inner_coordinates]
  change v 0*w 0+(-v 1)*(-w 1)=v 0*w 0+v 1*w 1
  ring

def flatten (v : Plane) : Plane := vec (v 0) 0
def projectionRows (n : ℕ) (v : Fin n → Plane) (σ : ℝ) (Z : Plane) : List (Plane × ℝ) :=
  List.ofFn (fun i => (σ • reflect (v i),inner ℝ (σ • reflect (v i)) Z)) ++
  List.ofFn (fun i => (σ • flatten (v i),inner ℝ (σ • flatten (v i)) Z))

theorem cone_shift_offset (ε : ℝ) (hε : 0 < ε) (v Z : Plane) (hv : v ∈ cone ε)
    (hZ : 0 ≤ Z 1) (hfit : Z 1 ≤ ε*Z 0) : 0 ≤ inner ℝ (reflect v) Z := by
  have hZ0 : 0 ≤ Z 0 := by nlinarith
  rw [inner_coordinates]
  change 0 ≤ v 0*Z 0+(-v 1)*Z 1
  have h1 := mul_le_mul_of_nonneg_right hv.2 hZ0
  have h2 := mul_le_mul_of_nonneg_left hfit hv.1
  nlinarith

theorem projectionRows_nonnegative (ε : ℝ) (hε : 0 < ε) (n : ℕ) (v : Fin n → Plane)
    (hv : ∀ i, v i ∈ cone ε) (σ : ℝ) (hσ : 0 ≤ σ) (Z : Plane)
    (hZ : 0 ≤ Z 1) (hfit : Z 1 ≤ ε*Z 0) :
    ∀ r ∈ projectionRows n v σ Z, 0 ≤ r.2 := by
  have hZ0 : 0 ≤ Z 0 := by nlinarith
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    change 0 ≤ inner ℝ (σ • reflect (v i)) Z
    rw [real_inner_smul_left]
    exact mul_nonneg hσ (cone_shift_offset ε hε (v i) Z (hv i) hZ hfit)
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    change 0 ≤ inner ℝ (σ • flatten (v i)) Z
    rw [real_inner_smul_left,flatten,inner_vec_left]
    have hv0 : 0 ≤ v i 0 := (mul_nonneg hε.le (hv i).1).trans (hv i).2
    nlinarith [mul_nonneg hσ (mul_nonneg hv0 hZ0)]

theorem reflected_plane_value (σ : ℝ) (v Z w : Plane) :
    inner ℝ (σ • reflect v) (Z+σ • reflect w)-inner ℝ (σ • reflect v) Z=
      σ^2*inner ℝ v w := by
  simp only [inner_add_right,real_inner_smul_left,real_inner_smul_right,reflect_inner]
  ring

theorem flat_plane_le (σ : ℝ) (hσ : 0 ≤ σ) (v Z w : Plane) (hv : 0 ≤ v 1) (hw : w 1 ≤ Z 1) :
    inner ℝ (σ • flatten v) w-inner ℝ (σ • flatten v) Z ≤
      inner ℝ (σ • reflect v) w-inner ℝ (σ • reflect v) Z := by
  simp only [real_inner_smul_left,inner_coordinates]
  change σ*(v 0*w 0+0*w 1)-σ*(v 0*Z 0+0*Z 1) ≤
    σ*(v 0*w 0+(-v 1)*w 1)-σ*(v 0*Z 0+(-v 1)*Z 1)
  nlinarith [mul_nonneg hσ (mul_nonneg hv (sub_nonneg.mpr hw))]

/-- The explicit doubled plane maximum preserves the projection data, while
also containing the horizontalized planes needed for gluing. -/
theorem projected_plane_supports (ε : ℝ) (hε : 0 < ε) (P : Profile (terminalAngle ε))
    (n : ℕ) (R : Fin n → Plane) (σ : ℝ) (hσ : 0 ≤ σ) (Z : Plane)
    (hZ : 0 ≤ Z 1) (hfit : Z 1 ≤ ε*Z 0)
    (horder : ∀ i, 0 ≤ (R i-arcProject ε hε P (R i)) 1) :
    let v := fun i => arcProject ε hε P (R i)
    ∃ hr : ∀ r ∈ projectionRows n v σ Z, 0 ≤ r.2,
    ∀ i, Moreau.Supports (Moreau.planeEpigraph (projectionRows n v σ Z) hr)
      (Z+σ • reflect (R i-v i)) (σ^2*inner ℝ (v i) (R i-v i)) (σ • reflect (v i)) := by
  let v := fun i => arcProject ε hε P (R i)
  have hmem (i : Fin n) : v i ∈ P.hull := ConvexProjection.project_mem _ _ _ _ (R i)
  have hnormal (i : Fin n) : ∀ w ∈ P.hull, inner ℝ (R i-v i) (w-v i) ≤ 0 :=
    ConvexProjection.project_normal _ _ _ _ (R i)
  have hcone (i : Fin n) : v i ∈ cone ε := hull_subset_cone ε hε P (hmem i)
  let hr := projectionRows_nonnegative ε hε n v hcone σ hσ Z hZ hfit
  refine ⟨hr,fun i => ?_⟩
  let z := Z+σ • reflect (R i-v i)
  let d := σ^2*inner ℝ (v i) (R i-v i)
  have hd : 0 ≤ d := by
    have h := hnormal i 0 P.zero_mem_hull
    rw [zero_sub,inner_neg_right] at h
    have hh : 0 ≤ inner ℝ (v i) (R i-v i) := by
      rw [real_inner_comm (R i-v i) (v i)]
      linarith
    exact mul_nonneg (sq_nonneg σ) hh
  have he : inner ℝ (σ • reflect (v i)) z-d=inner ℝ (σ • reflect (v i)) Z := by
    have hh := reflected_plane_value σ (v i) Z (R i-v i)
    dsimp [z,d]
    linarith
  apply Moreau.active_plane_supports _ hr z (σ • reflect (v i)) d hd
  · rw [he]
    exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  · intro row hrow
    have hbound (j : Fin n) : inner ℝ (σ • reflect (v j)) z-inner ℝ (σ • reflect (v j)) Z ≤ d := by
      rw [reflected_plane_value]
      have hn := hnormal i (v j) (hmem j)
      rw [inner_sub_right] at hn
      have hcomp : inner ℝ (v j) (R i-v i) ≤ inner ℝ (v i) (R i-v i) := by
        rw [real_inner_comm (R i-v i) (v j),real_inner_comm (R i-v i) (v i)]
        exact sub_nonpos.mp hn
      exact mul_le_mul_of_nonneg_left hcomp (sq_nonneg σ)
    rcases List.mem_append.mp hrow with hrow | hrow
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hrow
      exact hbound j
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hrow
      have hz : z 1 ≤ Z 1 := by
        change Z 1+σ*(-(R i-v i) 1) ≤ Z 1
        nlinarith [mul_nonneg hσ (horder i)]
      exact (flat_plane_le σ hσ (v j) Z z (hcone j).1 hz).trans (hbound j)

end
end SilverAudit.Arc
