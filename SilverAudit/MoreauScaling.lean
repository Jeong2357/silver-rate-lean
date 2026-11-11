-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.MoreauSegment
import SilverAudit.SignedPhase

namespace SilverAudit.Moreau
open Set
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def scaleRows (a : ℝ) (rows : List (E × ℝ)) : List (E × ℝ) :=
  rows.map (fun r => (a • r.1,a^2*r.2))

theorem inner_scale (a : ℝ) (x y : E) :
    inner ℝ (a • x) (a • y)=a^2*inner ℝ x y := by
  simp only [real_inner_smul_left,real_inner_smul_right]
  ring

theorem norm_sq_scale (a : ℝ) (x : E) : ‖a • x‖^2=a^2*‖x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,inner_scale,real_inner_self_eq_norm_sq]

theorem scaleRows_nonnegative (a : ℝ) (rows : List (E × ℝ))
    (hr : ∀ r ∈ rows, 0 ≤ r.2) : ∀ r ∈ scaleRows a rows, 0 ≤ r.2 := by
  intro r hm
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hm
  exact mul_nonneg (sq_nonneg a) (hr s hs)

theorem planeMaximum_scale (a : ℝ) (rows : List (E × ℝ)) (x : E) :
    planeMaximum (scaleRows a rows) (a • x)=a^2*planeMaximum rows x := by
  induction rows with
  | nil => simp [planeMaximum,scaleRows]
  | cons r rows ih =>
    change max (inner ℝ (a • r.1) (a • x)-a^2*r.2)
      (planeMaximum (scaleRows a rows) (a • x))=_
    rw [inner_scale,ih,← mul_sub]
    exact (mul_max_of_nonneg _ _ (sq_nonneg a)).symm

theorem plane_supports_iff (rows : List (E × ℝ)) (hr : ∀ r ∈ rows, 0 ≤ r.2)
    (z g : E) (d : ℝ) : Supports (planeEpigraph rows hr) z d g ↔
      planeMaximum rows z=d ∧ ∀ w, d+inner ℝ g (w-z) ≤ planeMaximum rows w := by
  constructor
  · intro h
    refine ⟨plane_value_of_supports rows hr z g d h,fun w => ?_⟩
    exact h.2 (w,planeMaximum rows w) (by change planeMaximum rows w ≤ planeMaximum rows w; rfl)
  · rintro ⟨he,hs⟩
    refine ⟨he.le,fun q hq => (hs q.1).trans hq⟩

theorem supports_scale (a : ℝ) (ha : a ≠ 0) (rows : List (E × ℝ))
    (hr : ∀ r ∈ rows, 0 ≤ r.2) (z g : E) (d : ℝ)
    (hs : Supports (planeEpigraph rows hr) z d g) :
    Supports (planeEpigraph (scaleRows a rows) (scaleRows_nonnegative a rows hr))
      (a • z) (a^2*d) (a • g) := by
  obtain ⟨hv,hs⟩ := (plane_supports_iff rows hr z g d).mp hs
  apply (plane_supports_iff _ _ _ _ _).mpr
  refine ⟨by rw [planeMaximum_scale,hv],fun w => ?_⟩
  have hw : w=a • (a⁻¹ • w) := by simp [smul_smul,ha]
  rw [hw,← smul_sub,inner_scale,planeMaximum_scale,← mul_add]
  exact mul_le_mul_of_nonneg_left (hs (a⁻¹ • w)) (sq_nonneg a)

variable [ProperSpace E]

theorem envelope_scale (a : ℝ) (ha : a ≠ 0) (rows : List (E × ℝ))
    (hr : ∀ r ∈ rows, 0 ≤ r.2) (x : E) :
    let P := planeEpigraph rows hr
    let Q := planeEpigraph (scaleRows a rows) (scaleRows_nonnegative a rows hr)
    gradient Q (a • x)=a • gradient P x ∧ envelope Q (a • x)=a^2*envelope P x := by
  let P := planeEpigraph rows hr
  let Q := planeEpigraph (scaleRows a rows) (scaleRows_nonnegative a rows hr)
  have h := envelope_interpolates Q (a • proximal P x) (a • gradient P x)
    (a^2*(minimizingPair P x).2)
    (supports_scale a ha rows hr _ _ _ (minimizingPair_supports P x))
  have he : a • proximal P x+a • gradient P x=a • x := by
    dsimp [gradient]
    module
  rw [he,norm_sq_scale] at h
  refine ⟨h.1,?_⟩
  change envelope Q (a • x)=a^2*((minimizingPair P x).2+‖x-proximal P x‖^2/2)
  rw [h.2]
  change a^2*(minimizingPair P x).2+a^2*‖x-proximal P x‖^2/2=_
  ring

theorem run_scale (a : ℝ) (grad scaledGrad : E → E)
    (hg : ∀ x, scaledGrad (a • x)=a • grad x) (h : List ℝ) (x : E) :
    SignedPhase.run h scaledGrad (a • x)=a • SignedPhase.run h grad x := by
  induction h generalizing x with
  | nil => rfl
  | cons b h ih =>
    change SignedPhase.run h scaledGrad (a • x-b • scaledGrad (a • x))=
      a • SignedPhase.run h grad (x-b • grad x)
    rw [hg]
    have he : a • x-b • (a • grad x)=a • (x-b • grad x) := by module
    rw [he,ih]

theorem run_envelope_scale (a : ℝ) (ha : a ≠ 0) (rows : List (E × ℝ))
    (hr : ∀ r ∈ rows, 0 ≤ r.2) (h : List ℝ) (x : E) :
    SignedPhase.run h
      (gradient (planeEpigraph (scaleRows a rows) (scaleRows_nonnegative a rows hr))) (a • x)=
      a • SignedPhase.run h (gradient (planeEpigraph rows hr)) x :=
  run_scale a _ _ (fun y => (envelope_scale a ha rows hr y).1) h x

theorem interface_scale (a c C : ℝ) (rows : List (E × ℝ)) (X z g : E)
    (hz : 0 ≤ inner ℝ X z) (hg : 0 ≤ inner ℝ X g)
    (hupper : inner ℝ X g ≤ C*‖X‖^2)
    (hlower : c*inner ℝ X z ≤ planeMaximum rows z) :
    0 ≤ inner ℝ (a • X) (a • z) ∧ 0 ≤ inner ℝ (a • X) (a • g) ∧
    inner ℝ (a • X) (a • g) ≤ C*‖a • X‖^2 ∧
    c*inner ℝ (a • X) (a • z) ≤ planeMaximum (scaleRows a rows) (a • z) := by
  simp only [inner_scale,norm_sq_scale,planeMaximum_scale]
  refine ⟨mul_nonneg (sq_nonneg a) hz,mul_nonneg (sq_nonneg a) hg,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hupper (sq_nonneg a)]
  · nlinarith [mul_le_mul_of_nonneg_left hlower (sq_nonneg a)]

end
end SilverAudit.Moreau
