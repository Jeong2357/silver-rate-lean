-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighNormalization

namespace SilverAudit.Trajectory
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n m : ℕ}

def Data.castLength (D : Data E n) (h : n=m) : Data E m := h ▸ D

theorem Data.castLength_steps (D : Data E n) (h : n=m) :
    List.ofFn (D.castLength h).steps=List.ofFn D.steps := by cases h; rfl
theorem Data.castLength_source (D : Data E n) (h : n=m) : (D.castLength h).x 0=D.x 0 := by cases h; rfl
theorem Data.castLength_bounds (D : Data E n) (h : n=m) (H : ℝ) (hb : SourceBounds D H) :
    SourceBounds (D.castLength h) H := by cases h; exact hb
theorem Data.castLength_energy (D : Data E n) (h : n=m) :
    (D.castLength h).d (Fin.last m)+‖(D.castLength h).g (Fin.last m)‖^2/2=
      D.d (Fin.last n)+‖D.g (Fin.last n)‖^2/2 := by cases h; rfl

end
end SilverAudit.Trajectory
