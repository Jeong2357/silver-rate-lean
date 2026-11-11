-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ShallowScalarGeometry

namespace SilverAudit.Shallow
open Set
noncomputable section
set_option maxHeartbeats 3800000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def extendedRows {n : ℕ} (D : Trajectory.Data E n) (X Y : E) (a H u C : ℝ) : List (E × ℝ) :=
  (firstGradient X Y a H,C)::(secondGradient Y a u,0)::D.rows

theorem extendedRows_nonnegative {n : ℕ} (D : Trajectory.Data E n) (X Y : E) (a H u C : ℝ) (hC : 0 ≤ C) :
    ∀ r ∈ extendedRows D X Y a H u C,0 ≤ r.2 := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hC
  rcases List.mem_cons.mp hr with rfl | hr
  · exact le_rfl
  · exact D.rows_nonnegative r hr

theorem listed_plane_supports (rows : List (E × ℝ)) (hc : ∀ r ∈ rows,0 ≤ r.2)
    (g : E) (c : ℝ) (hr : (g,c) ∈ rows) (z : E) (hd : 0 ≤ inner ℝ g z-c)
    (ht : ∀ r ∈ rows,inner ℝ r.1 z-r.2 ≤ inner ℝ g z-c) :
    Moreau.Supports (Moreau.planeEpigraph rows hc) z (inner ℝ g z-c) g := by
  apply Moreau.active_plane_supports rows hc z g _ hd
  · have heq : inner ℝ g z-(inner ℝ g z-c)=c := by ring
    rwa [heq]
  · exact ht

/-- Both new planes are inactive at the original finite trajectory data,
using precisely the tapered-arc frozen-height lower bound. -/
theorem extendedRows_preserves {n : ℕ} (D : Trajectory.Data E n) (X Y : E) (a H u Z F : ℝ)
    (ha : 0 ≤ a) (hH : 0<H) (hu : 0<u) (hZ : 0 ≤ Z) (hF : 0<F) (hsmall : a*F ≤ H)
    (hXz : ∀ i,inner ℝ X (D.z i)=0) (hYz : ∀ i,0 ≤ inner ℝ Y (D.z i))
    (hheight : ∀ i,max (inner ℝ Y (D.z i)-Z*‖Y‖^2) 0/F ≤ D.d i) :
    let C := a*‖Y‖^2*Z/H
    ∀ i,Moreau.Supports (Moreau.planeEpigraph (extendedRows D X Y a H u C)
      (extendedRows_nonnegative D X Y a H u C (by positivity))) (D.z i) (D.d i) (D.g i) := by
  dsimp only
  let C := a*‖Y‖^2*Z/H
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let rows := extendedRows D X Y a H u C
  have hcoeff : a/H ≤ 1/F := (div_le_div_iff₀ hH hF).mpr (by simpa only [one_mul] using hsmall)
  intro i
  have hP : inner ℝ (firstGradient X Y a H) (D.z i)-C ≤ D.d i := by
    have heq : inner ℝ (firstGradient X Y a H) (D.z i)-C=
        (a/H)*(inner ℝ Y (D.z i)-Z*‖Y‖^2) := by
      simp only [firstGradient,real_inner_smul_left,inner_add_left,hXz i,zero_add]
      dsimp only [C]
      ring
    rw [heq]
    calc
      _ ≤ (a/H)*max (inner ℝ Y (D.z i)-Z*‖Y‖^2) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (div_nonneg ha hH.le)
      _ ≤ (1/F)*max (inner ℝ Y (D.z i)-Z*‖Y‖^2) 0 :=
        mul_le_mul_of_nonneg_right hcoeff (le_max_right _ _)
      _ = max (inner ℝ Y (D.z i)-Z*‖Y‖^2) 0/F := by ring
      _ ≤ _ := hheight i
  have hQ : inner ℝ (secondGradient Y a u) (D.z i) ≤ D.d i := by
    simp only [secondGradient,real_inner_smul_left]
    exact (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hu.le) (hYz i)).trans (D.nonnegative i)
  apply Moreau.active_plane_supports rows (extendedRows_nonnegative D X Y a H u C hC) _ _ _ (D.nonnegative i)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hP
    rcases List.mem_cons.mp hr with rfl | hr
    · simpa only [sub_zero] using hQ
    · exact (Moreau.plane_le_maximum D.rows r hr (D.z i)).trans (D.rows_support i).1

/-- The first constant-gradient phase is supported at every signed query,
including the overshoot caused by negative steps. -/
theorem extendedRows_first_phase {n : ℕ} (D : Trajectory.Data E n) (X Y : E) (a H u C t k ε L v : ℝ)
    (ht : 0<t) (hk : 0<k) (hu : 0<u) (hH : H=t+k) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hXY : inner ℝ X Y=0)
    (hnorm : a^2*(t*(H+u)/(k*u))*‖Y‖^2+(H^2/k)*C ≤ ‖X‖^2)
    (hheight : (7/4)*((t/k)*a^2*‖Y‖^2+(H^2/k)*C) ≤ ‖X‖^2)
    (hroom : (ε/H)*a*L ≤ ‖X‖^2/H-C)
    (hXg : ∀ i,inner ℝ (D.g i) X=0)
    (hYg : ∀ i,0 ≤ inner ℝ (D.g i) Y ∧ inner ℝ (D.g i) Y ≤ L)
    (hv : k/H ≤ v) (hvε : v ≤ 1+ε/H) :
    let rows := extendedRows D X Y a H u C
    let z := firstPoint X Y a v
    let d := inner ℝ (firstGradient X Y a H) z-C
    Moreau.Supports (Moreau.planeEpigraph rows (extendedRows_nonnegative D X Y a H u C hC)) z d
      (firstGradient X Y a H) ∧
      0 ≤ inner ℝ X z ∧ 3*inner ℝ X z/(7*H) ≤ d := by
  dsimp only
  have hHpos : 0<H := by linarith
  have hscalar := first_planes_domination t k u H (‖X‖^2) (‖Y‖^2) a C v ht hk hu hH
    (sq_nonneg _) (sq_nonneg _) hnorm hheight hv
  have hP : inner ℝ (firstGradient X Y a H) (firstPoint X Y a v)-C=firstValue (‖X‖^2) (‖Y‖^2) a H C v :=
    first_plane_value X Y a H C v hXY
  have hQ : inner ℝ (secondGradient Y a u) (firstPoint X Y a v)=secondValue (‖Y‖^2) a u v :=
    second_plane_value X Y a u v hXY
  have hrows : ∀ r ∈ D.rows,inner ℝ r.1 (firstPoint X Y a v)-r.2 ≤
      inner ℝ (firstGradient X Y a H) (firstPoint X Y a v)-C := by
    intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    have hc := sub_nonneg.mpr (D.origin i)
    by_cases hv1 : v ≤ 1
    · exact (old_plane_first_nonpositive X Y (D.g i) a v _ (hXg i) (hYg i).1 ha hv1 hc).trans
        (by rw [hP]; exact hscalar.2.2)
    · have hh := old_plane_first_overshoot X Y (D.g i) a v _ ε H L (hXg i) ha hc hHpos
        (le_of_not_ge hv1) hvε (hYg i).1 (hYg i).2
      have hafter := firstValue_after_one (‖X‖^2) (‖Y‖^2) a H C v (sq_nonneg _) (sq_nonneg _) hHpos (le_of_not_ge hv1)
      rw [hP]
      exact hh.trans (hroom.trans hafter)
  refine ⟨?_,?_,?_⟩
  · apply listed_plane_supports _ _ _ C List.mem_cons_self _
      (by rw [hP]; exact hscalar.2.2)
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact le_rfl
    rcases List.mem_cons.mp hr with rfl | hr
    · simpa only [sub_zero,hP,hQ] using hscalar.1
    · exact hrows r hr
  · rw [source_firstPoint X Y a v hXY]
    exact mul_nonneg ((div_nonneg hk.le hHpos.le).trans hv) (sq_nonneg _)
  · rw [hP,source_firstPoint X Y a v hXY]
    simpa only [mul_assoc] using hscalar.2.1

/-- The second constant-gradient phase is supported on the entire negative
Y ray, so arbitrary negative signed prefixes are permitted. -/
theorem extendedRows_second_phase {n : ℕ} (D : Trajectory.Data E n) (X Y : E) (a H u C b : ℝ)
    (ha : 0 ≤ a) (hH : 0<H) (hu : 0<u) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hXY : inner ℝ X Y=0) (hYg : ∀ i,0 ≤ inner ℝ (D.g i) Y) :
    Moreau.Supports (Moreau.planeEpigraph (extendedRows D X Y a H u C)
      (extendedRows_nonnegative D X Y a H u C hC)) (-b • Y)
      (inner ℝ (secondGradient Y a u) (-b • Y)) (secondGradient Y a u) := by
  have hneg := second_negative_ray X Y a H u C b hXY ha hH hu hC hb
  have hs : Moreau.Supports (Moreau.planeEpigraph (extendedRows D X Y a H u C)
      (extendedRows_nonnegative D X Y a H u C hC)) (-b • Y)
      (inner ℝ (secondGradient Y a u) (-b • Y)-0) (secondGradient Y a u) := by
    apply listed_plane_supports _ _ _ 0 (List.mem_cons_of_mem _ List.mem_cons_self) _
      (by simpa only [sub_zero] using hneg.2)
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hneg.1.trans (by simpa only [sub_zero] using hneg.2)
    rcases List.mem_cons.mp hr with rfl | hr
    · exact le_rfl
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
      have hc := D.origin i
      simp only [real_inner_smul_right,sub_zero]
      have hn := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (hYg i)
      have hnonneg := hneg.2
      simp only [real_inner_smul_right] at hnonneg
      linarith only [hn,hc,hnonneg]
  simpa only [sub_zero] using hs

end
end SilverAudit.Shallow
