-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.FiniteOrbit

namespace SilverAudit.Moreau
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def coordinateErase (Y z : E) : E := z-inner ℝ Y z • Y

theorem coordinateErase_objective (Y : E) (hY : ‖Y‖^2=1) (x : E) (hx : inner ℝ Y x=0)
    (p : E × ℝ) : objective x (coordinateErase Y p.1,p.2)=objective x p-(inner ℝ Y p.1)^2/2 := by
  have he : x-coordinateErase Y p.1=(x-p.1)+inner ℝ Y p.1 • Y := by unfold coordinateErase; abel
  have hi : inner ℝ (x-p.1) Y= -inner ℝ Y p.1 := by
    rw [inner_sub_left]
    have h1 : inner ℝ x Y=0 := (real_inner_comm Y x).trans hx
    rw [h1,real_inner_comm Y p.1,zero_sub]
  unfold objective
  rw [he,norm_add_sq_real,real_inner_smul_right,hi,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hY]
  ring

variable [ProperSpace E]
theorem unit_coordinate_frozen (P : Epigraph E) (Y : E) (hY : ‖Y‖^2=1)
    (hfreeze : ∀ p ∈ P.carrier, (coordinateErase Y p.1,p.2) ∈ P.carrier)
    (x : E) (hx : inner ℝ Y x=0) :
    inner ℝ Y (proximal P x)=0 ∧ inner ℝ Y (gradient P x)=0 := by
  have hm := minimizingPair_min P x (coordinateErase Y (proximal P x),(minimizingPair P x).2)
    (hfreeze _ (minimizingPair_mem P x))
  have he := coordinateErase_objective Y hY x hx (proximal P x,(minimizingPair P x).2)
  have he' : objective x (coordinateErase Y (proximal P x),(minimizingPair P x).2)=
      envelope P x-(inner ℝ Y (proximal P x))^2/2 := he
  have hz : inner ℝ Y (proximal P x)=0 := by nlinarith [he',sq_nonneg (inner ℝ Y (proximal P x))]
  refine ⟨hz,?_⟩
  change inner ℝ Y (x-proximal P x)=0
  rw [inner_sub_right,hx,hz,sub_self]

theorem frozen_orbit (P : Epigraph E) (Y : E) (hY : ‖Y‖^2=1)
    (hfreeze : ∀ p ∈ P.carrier, (coordinateErase Y p.1,p.2) ∈ P.carrier)
    (n : ℕ) (steps : Fin n → ℝ) (x : E) (hx : inner ℝ Y x=0) :
    ∀ t : Fin (n+1), inner ℝ Y (Trajectory.orbit n steps (gradient P) x t)=0 ∧
      inner ℝ Y (proximal P (Trajectory.orbit n steps (gradient P) x t))=0 ∧
      inner ℝ Y (gradient P (Trajectory.orbit n steps (gradient P) x t))=0 := by
  have hall : ∀ t : Fin (n+1), inner ℝ Y (Trajectory.orbit n steps (gradient P) x t)=0 := by
    intro t
    induction t using Fin.induction with
    | zero => simpa only [Trajectory.orbit_zero] using hx
    | succ t ih =>
      have hg := (unit_coordinate_frozen P Y hY hfreeze _ ih).2
      rw [Trajectory.orbit_succ,inner_sub_right,real_inner_smul_right,ih,hg,mul_zero,sub_self]
  exact fun t => ⟨hall t,unit_coordinate_frozen P Y hY hfreeze _ (hall t)⟩

end
end SilverAudit.Moreau
