-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TrajectoryIsometry

namespace SilverAudit.Trajectory
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- The canonical finite-plane potential realizes every point of the supplied
compatible finite trajectory, including all signed updates. -/
theorem Data.realization {n : ℕ} (D : Data E n) :
    let P := Moreau.planeEpigraph D.rows D.rows_nonnegative
    ∀ t : Fin (n+1),
      SignedPhase.run ((List.ofFn D.steps).take t.val) (Moreau.gradient P) (D.x 0)=D.x t ∧
      Moreau.gradient P (D.x t)=D.g t ∧ Moreau.envelope P (D.x t)=D.d t+‖D.g t‖^2/2 := by
  dsimp only
  let P := Moreau.planeEpigraph D.rows D.rows_nonnegative
  have hvalues (t : Fin (n+1)) : Moreau.gradient P (D.x t)=D.g t ∧
      Moreau.envelope P (D.x t)=D.d t+‖D.g t‖^2/2 := by
    rw [D.split t]
    exact Moreau.envelope_interpolates P (D.z t) (D.g t) (D.d t) (D.rows_support t)
  intro t
  refine ⟨?_,hvalues t⟩
  have hr := D.follow n (LinearMap.id : E →ₗ[ℝ] E) (Moreau.gradient P)
    (fun s => (hvalues s).1) t
  exact hr

end
end SilverAudit.Trajectory
