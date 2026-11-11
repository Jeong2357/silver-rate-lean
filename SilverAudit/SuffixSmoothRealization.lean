-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ActualSuffixPreservation

namespace SilverAudit.Trajectory
open SignedPhase
noncomputable section
set_option maxHeartbeats 5000000
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [ProperSpace F]

/-- One and the same isometric embedding is reached after the original
front schedule and preserves every retained proximal point, gradient
and value for the actual canonical smooth realization. -/
theorem PreservesSuffix.realizes_suffix {n m : ℕ} {D : Data E n} {Q : Data F m}
    (h : PreservesSuffix Q D) (front : List ℝ) (hsteps : List.ofFn Q.steps=front++List.ofFn D.steps) :
    let P := Moreau.planeEpigraph Q.rows Q.rows_nonnegative
    ∃ U : E →ₗᵢ[ℝ] F,run front (Moreau.gradient P) (Q.x 0)=U (D.x 0) ∧
      ∀ i : Fin (n+1),Moreau.gradient P (U (D.x i))=U (D.g i) ∧
        Moreau.envelope P (U (D.x i))=D.d i+‖D.g i‖^2/2 ∧ Moreau.proximal P (U (D.x i))=U (D.z i) := by
  dsimp only
  obtain ⟨U,a,ha,hU⟩ := h
  have hlength := congrArg List.length hsteps
  simp only [List.length_ofFn,List.length_append] at hlength
  have hoff : a=front.length := by omega
  have htake : (List.ofFn Q.steps).take a=front := by
    rw [hsteps,hoff]
    exact List.take_left' rfl
  have hreach := (Q.realization (suffixIndex a ha 0)).1
  change run ((List.ofFn Q.steps).take a) _ (Q.x 0)=Q.x (suffixIndex a ha 0) at hreach
  rw [htake,(hU 0).1] at hreach
  refine ⟨U,hreach,?_⟩
  intro i
  let j := suffixIndex a ha i
  obtain ⟨hx,hz,hg,hd⟩ := hU i
  obtain ⟨htrace,hgrad,hvalue⟩ := Q.realization j
  have hprox : Moreau.proximal (Moreau.planeEpigraph Q.rows Q.rows_nonnegative) (Q.x j)=Q.z j := by
    calc
      _ = Q.x j-Moreau.gradient (Moreau.planeEpigraph Q.rows Q.rows_nonnegative) (Q.x j) := by unfold Moreau.gradient; abel
      _ = Q.x j-Q.g j := by rw [hgrad]
      _ = _ := by rw [Q.split j]; abel
  rw [hx,hg] at hgrad
  rw [hx,hg,hd,U.norm_map] at hvalue
  rw [hx,hz] at hprox
  exact ⟨hgrad,hvalue,hprox⟩

end
end SilverAudit.Trajectory
