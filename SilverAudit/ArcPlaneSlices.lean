-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ArcProjectionPlanes

namespace SilverAudit.Arc
open Set
noncomputable section
set_option maxHeartbeats 800000

def flatRows (n : ℕ) (v : Fin n → Plane) (σ : ℝ) (Z : Plane) : List (Plane × ℝ) :=
  List.ofFn (fun i => (σ • flatten (v i),inner ℝ (σ • flatten (v i)) Z))
def horizontalPotential (n : ℕ) (v : Fin n → Plane) (σ : ℝ) (Z : Plane) (x : ℝ) : ℝ :=
  Moreau.planeMaximum (flatRows n v σ Z) (vec x (Z 1))

theorem planeMaximum_mono (a b : List (Plane × ℝ)) (h : ∀ r ∈ a, r ∈ b) (x : Plane) :
    Moreau.planeMaximum a x ≤ Moreau.planeMaximum b x := by
  apply (Moreau.planeMaximum_le _ _ _).mpr
  exact ⟨Moreau.planeMaximum_nonnegative _ _,fun r hr => Moreau.plane_le_maximum b r (h r hr) x⟩

theorem planeMaximum_congr_values (rows : List (Plane × ℝ)) (x y : Plane)
    (h : ∀ r ∈ rows, inner ℝ r.1 x-r.2=inner ℝ r.1 y-r.2) :
    Moreau.planeMaximum rows x=Moreau.planeMaximum rows y := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    change max (inner ℝ r.1 x-r.2) (Moreau.planeMaximum rows x)=
      max (inner ℝ r.1 y-r.2) (Moreau.planeMaximum rows y)
    rw [h r (List.mem_cons_self),ih (fun s hs => h s (List.mem_cons_of_mem _ hs))]

theorem flatRows_value (n : ℕ) (v : Fin n → Plane) (σ : ℝ) (Z x : Plane) :
    Moreau.planeMaximum (flatRows n v σ Z) x=horizontalPotential n v σ Z (x 0) := by
  apply planeMaximum_congr_values
  intro r hr
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  simp only [real_inner_smul_left,inner_coordinates]
  change σ*(v i 0*x 0+0*x 1)-σ*(v i 0*Z 0+0*Z 1)=
    σ*(v i 0*x 0+0*Z 1)-σ*(v i 0*Z 0+0*Z 1)
  ring

theorem horizontalPotential_convex (n : ℕ) (v : Fin n → Plane) (σ : ℝ) (Z : Plane) :
    ConvexOn ℝ univ (horizontalPotential n v σ Z) := by
  refine ⟨convex_univ,fun x hx y hy a b ha hb hab => ?_⟩
  have h := (Moreau.planeMaximum_convex (flatRows n v σ Z)).2
    (mem_univ (vec x (Z 1))) (mem_univ (vec y (Z 1))) ha hb hab
  have he : vec (a*x+b*y) (Z 1)=a • vec x (Z 1)+b • vec y (Z 1) := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i
    · rfl
    · change Z 1=a*Z 1+b*Z 1
      linear_combination -(Z 1)*hab
  change Moreau.planeMaximum _ (vec (a*x+b*y) (Z 1)) ≤ _
  rw [he]
  exact h

theorem horizontalPotential_nonnegative (n : ℕ) (v : Fin n → Plane) (σ : ℝ) (Z : Plane) (x : ℝ) :
    0 ≤ horizontalPotential n v σ Z x := Moreau.planeMaximum_nonnegative _ _

theorem projected_potential_above_slice (n : ℕ) (v : Fin n → Plane) (σ : ℝ) (Z x : Plane) :
    horizontalPotential n v σ Z (x 0) ≤ Moreau.planeMaximum (projectionRows n v σ Z) x := by
  rw [← flatRows_value]
  apply planeMaximum_mono
  intro r hr
  exact List.mem_append_right _ hr

theorem projected_potential_slice (n : ℕ) (v : Fin n → Plane) (σ : ℝ) (hσ : 0 ≤ σ)
    (hv : ∀ i, 0 ≤ v i 1) (Z x : Plane) (hx : Z 1 ≤ x 1) :
    Moreau.planeMaximum (projectionRows n v σ Z) x=horizontalPotential n v σ Z (x 0) := by
  apply le_antisymm _ (projected_potential_above_slice n v σ Z x)
  rw [← flatRows_value]
  apply (Moreau.planeMaximum_le _ _ _).mpr
  refine ⟨Moreau.planeMaximum_nonnegative _ _,fun r hr => ?_⟩
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    have hle : inner ℝ (σ • reflect (v i)) x-inner ℝ (σ • reflect (v i)) Z ≤
        inner ℝ (σ • flatten (v i)) x-inner ℝ (σ • flatten (v i)) Z := by
      simp only [real_inner_smul_left,inner_coordinates]
      change σ*(v i 0*x 0+(-v i 1)*x 1)-σ*(v i 0*Z 0+(-v i 1)*Z 1) ≤
        σ*(v i 0*x 0+0*x 1)-σ*(v i 0*Z 0+0*Z 1)
      nlinarith [mul_nonneg hσ (mul_nonneg (hv i) (sub_nonneg.mpr hx))]
    have hm : (σ • flatten (v i),inner ℝ (σ • flatten (v i)) Z) ∈ flatRows n v σ Z :=
      List.mem_ofFn.mpr ⟨i,rfl⟩
    exact hle.trans (Moreau.plane_le_maximum _ _ hm x)
  · exact Moreau.plane_le_maximum _ r hr x

theorem projected_potential_zero_region (ε : ℝ) (hε : 0 < ε) (n : ℕ) (v : Fin n → Plane)
    (hv : ∀ i, v i ∈ cone ε) (σ : ℝ) (hσ : 0 ≤ σ) (Z : Plane) (ell : ℝ)
    (hell : ell ≤ Z 1) (hfit : Z 1-ell ≤ ε*Z 0) (x : Plane) (hx : x 0 ≤ 0) (hy : ell ≤ x 1) :
    Moreau.planeMaximum (projectionRows n v σ Z) x=0 := by
  have hZ0 : 0 ≤ Z 0 := by nlinarith
  apply le_antisymm _ (Moreau.planeMaximum_nonnegative _ _)
  apply (Moreau.planeMaximum_le _ _ _).mpr
  refine ⟨le_rfl,fun row hrow => ?_⟩
  have hvalue (i : Fin n) : inner ℝ (σ • reflect (v i)) x-inner ℝ (σ • reflect (v i)) Z ≤ 0 := by
    have hbase := cone_shift_offset ε hε (v i) (vec (Z 0) (Z 1-ell)) (hv i)
      (sub_nonneg.mpr hell) hfit
    rw [inner_coordinates] at hbase
    change 0 ≤ v i 0*Z 0+(-v i 1)*(Z 1-ell) at hbase
    have hv0 : 0 ≤ v i 0 := (mul_nonneg hε.le (hv i).1).trans (hv i).2
    have hxprod := mul_nonpos_of_nonneg_of_nonpos hv0 hx
    have hyprod := mul_le_mul_of_nonneg_left hy (hv i).1
    have htotal : inner ℝ (reflect (v i)) x-inner ℝ (reflect (v i)) Z ≤ 0 := by
      rw [inner_coordinates,inner_coordinates]
      change v i 0*x 0+(-v i 1)*x 1-(v i 0*Z 0+(-v i 1)*Z 1) ≤ 0
      nlinarith
    simp only [real_inner_smul_left]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hσ htotal]
  rcases List.mem_append.mp hrow with hrow | hrow
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hrow
    exact hvalue i
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hrow
    have hv0 : 0 ≤ v i 0 := (mul_nonneg hε.le (hv i).1).trans (hv i).2
    have hh := mul_nonpos_of_nonneg_of_nonpos hσ (mul_nonpos_of_nonneg_of_nonpos hv0 (show x 0-Z 0 ≤ 0 by linarith))
    simp only [real_inner_smul_left,flatten,inner_vec_left]
    nlinarith

end
end SilverAudit.Arc
