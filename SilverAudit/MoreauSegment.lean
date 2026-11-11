-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.FiniteInterpolation

namespace SilverAudit.Moreau
open Set
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem supports_segment (P : Epigraph E) (z w g : E) (d e a b : ℝ)
    (hz : Supports P z d g) (hw : Supports P w e g)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    Supports P (a • z+b • w) (a*d+b*e) g := by
  refine ⟨P.convex hz.1 hw.1 ha hb hab,fun q hq => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hz.2 q hq) ha
  have h2 := mul_le_mul_of_nonneg_left (hw.2 q hq) hb
  simp only [inner_sub_right,inner_add_right,real_inner_smul_right] at *
  have hq2 : (a+b)*q.2=q.2 := by rw [hab,one_mul]
  have hg : (a+b)*inner ℝ g q.1=inner ℝ g q.1 := by rw [hab,one_mul]
  nlinarith

theorem supports_line (P : Epigraph E) (x v g : E) (d a b s : ℝ)
    (ha : a ≤ s) (hb : s ≤ b)
    (hleft : Supports P (x-a • v) (d-a*inner ℝ g v) g)
    (hright : Supports P (x-b • v) (d-b*inner ℝ g v) g) :
    Supports P (x-s • v) (d-s*inner ℝ g v) g := by
  by_cases he : a=b
  · have hs : s=a := by linarith
    simpa only [hs] using hleft
  have hab : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne (ha.trans hb) he)
  let t := (s-a)/(b-a)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) hab.le
  have ht1 : t ≤ 1 := (div_le_one hab).mpr (by linarith)
  have heq : (1-t)*a+t*b=s := by dsimp [t]; field_simp; ring
  have h := supports_segment P (x-a • v) (x-b • v) g
    (d-a*inner ℝ g v) (d-b*inner ℝ g v) (1-t) t hleft hright
    (by linarith) ht (by ring)
  have hv : (1-t) • (x-a • v)+t • (x-b • v)=x-s • v := by
    rw [← heq]
    module
  have hd : (1-t)*(d-a*inner ℝ g v)+t*(d-b*inner ℝ g v)=d-s*inner ℝ g v := by
    rw [← heq]
    ring
  simpa only [hv,hd] using h

theorem gradient_on_line [ProperSpace E] (P : Epigraph E) (x v g : E) (d a b s : ℝ)
    (ha : a ≤ s) (hb : s ≤ b)
    (hleft : Supports P (x-g-a • v) (d-a*inner ℝ g v) g)
    (hright : Supports P (x-g-b • v) (d-b*inner ℝ g v) g) :
    gradient P (x-s • v)=g ∧ envelope P (x-s • v)=d-s*inner ℝ g v+‖g‖^2/2 := by
  have h := envelope_interpolates P (x-g-s • v) g _
    (supports_line P (x-g) v g d a b s ha hb hleft hright)
  have he : x-g-s • v+g=x-s • v := by abel
  simpa only [he] using h

theorem supports_height_difference (P : Epigraph E) (z w g : E) (d e : ℝ)
    (hz : Supports P z d g) (hw : Supports P w e g) : e=d+inner ℝ g (w-z) := by
  have h1 := hz.2 (w,e) hw.1
  have h2 := hw.2 (z,d) hz.1
  simp only [inner_sub_right] at *
  linarith

theorem gradient_on_line_of_endpoints [ProperSpace E] (P : Epigraph E) (x v g : E)
    (a b s da db : ℝ) (ha : a ≤ s) (hb : s ≤ b)
    (hleft : Supports P (x-g-a • v) da g)
    (hright : Supports P (x-g-b • v) db g) : gradient P (x-s • v)=g := by
  have h := supports_height_difference P (x-g-a • v) (x-g-b • v) g da db hleft hright
  have he : (x-g-b • v)-(x-g-a • v)=(a-b) • v := by module
  rw [he,real_inner_smul_right] at h
  have hl : Supports P (x-g-a • v) ((da+a*inner ℝ g v)-a*inner ℝ g v) g := by
    simpa only [add_sub_cancel_right] using hleft
  have hr : Supports P (x-g-b • v) ((da+a*inner ℝ g v)-b*inner ℝ g v) g := by
    have hd : (da+a*inner ℝ g v)-b*inner ℝ g v=db := by rw [h]; ring
    simpa only [hd] using hright
  exact (gradient_on_line P x v g _ a b s ha hb hl hr).1

theorem plane_value_of_supports (rows : List (E × ℝ)) (hc : ∀ r ∈ rows, 0 ≤ r.2)
    (z g : E) (d : ℝ) (hs : Supports (planeEpigraph rows hc) z d g) : planeMaximum rows z=d := by
  apply le_antisymm hs.1
  have h := hs.2 (z,planeMaximum rows z) (by change planeMaximum rows z ≤ planeMaximum rows z; exact le_rfl)
  simpa only [sub_self,inner_zero_right,add_zero] using h

theorem line_supports_interface (P : Epigraph E) (x v g X : E) (a b s da db c : ℝ)
    (ha : a ≤ s) (hb : s ≤ b)
    (hl : Supports P (x-g-a • v) da g) (hr : Supports P (x-g-b • v) db g)
    (hxl : 0 ≤ inner ℝ X (x-g-a • v)) (hxr : 0 ≤ inner ℝ X (x-g-b • v))
    (hdl : c*inner ℝ X (x-g-a • v) ≤ da) (hdr : c*inner ℝ X (x-g-b • v) ≤ db) :
    ∃ d, Supports P (x-g-s • v) d g ∧ 0 ≤ inner ℝ X (x-g-s • v) ∧
      c*inner ℝ X (x-g-s • v) ≤ d := by
  by_cases he : a=b
  · have hs : s=a := by linarith
    subst s
    exact ⟨da,hl,hxl,hdl⟩
  have hab : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne (ha.trans hb) he)
  let t := (s-a)/(b-a)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) hab.le
  have ht1 : t ≤ 1 := (div_le_one hab).mpr (by linarith)
  have htn : 0 ≤ 1-t := by linarith
  have heq : (1-t)*a+t*b=s := by dsimp [t]; field_simp; ring
  have hz : (1-t) • (x-g-a • v)+t • (x-g-b • v)=x-g-s • v := by rw [← heq]; module
  have hsup := supports_segment P _ _ g da db (1-t) t hl hr htn ht (by ring)
  rw [hz] at hsup
  refine ⟨(1-t)*da+t*db,hsup,?_,?_⟩
  · rw [← hz,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    exact add_nonneg (mul_nonneg htn hxl) (mul_nonneg ht hxr)
  · rw [← hz,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    have h1 := mul_le_mul_of_nonneg_left hdl htn
    have h2 := mul_le_mul_of_nonneg_left hdr ht
    nlinarith

end
end SilverAudit.Moreau
