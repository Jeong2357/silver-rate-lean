-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ArcProjectionHeight
import SilverAudit.MoreauTrace

namespace SilverAudit.Arc
open Set
noncomputable section
set_option maxHeartbeats 800000

theorem shifted_supported_trace (ε : ℝ) (hε : 0 < ε) (P : Profile (terminalAngle ε))
    (n : ℕ) (R : Fin (n+1) → Plane) (steps : Fin n → ℝ)
    (hupdate : ∀ i : Fin n, R i.succ=R i.castSucc-steps i • arcProject ε hε P (R i.castSucc))
    (σ : ℝ) (hσ : 0 ≤ σ) (Z : Plane) (hZ : 0 ≤ Z 1) (hfit : Z 1 ≤ ε*Z 0)
    (horder : ∀ i, 0 ≤ (R i-arcProject ε hε P (R i)) 1) (b : ℝ) :
    let v := fun i => arcProject ε hε P (R i)
    ∃ hr : ∀ r ∈ projectionRows (n+1) v σ Z, 0 ≤ r.2,
    ∃ D : Trajectory.Data Plane (n+1),
      D.steps=Fin.snoc steps b ∧
      (∀ i : Fin (n+1),
        D.x i.castSucc=Z+σ • reflect (R i) ∧
        D.z i.castSucc=Z+σ • reflect (R i-v i) ∧
        D.g i.castSucc=σ • reflect (v i) ∧
        D.d i.castSucc=σ^2*inner ℝ (v i) (R i-v i)) ∧
      D.x (Fin.last (n+1))=Z+σ • reflect (R (Fin.last n))-b • (σ • reflect (v (Fin.last n))) ∧
      (∀ i, Moreau.Supports (Moreau.planeEpigraph (projectionRows (n+1) v σ Z) hr)
        (D.z i) (D.d i) (D.g i)) ∧
      (∀ i, Moreau.gradient (Moreau.planeEpigraph (projectionRows (n+1) v σ Z) hr) (D.x i)=D.g i ∧
        Moreau.envelope (Moreau.planeEpigraph (projectionRows (n+1) v σ Z) hr) (D.x i)=D.d i+‖D.g i‖^2/2) ∧
      (∀ i, Moreau.planeMaximum (projectionRows (n+1) v σ Z) (D.z i)=D.d i) := by
  let v := fun i => arcProject ε hε P (R i)
  let x := fun i => Z+σ • reflect (R i)
  let z := fun i => Z+σ • reflect (R i-v i)
  let g := fun i => σ • reflect (v i)
  let d := fun i => σ^2*inner ℝ (v i) (R i-v i)
  obtain ⟨hr,hs⟩ := projected_plane_supports ε hε P (n+1) R σ hσ Z hZ hfit horder
  let Q := Moreau.planeEpigraph (projectionRows (n+1) v σ Z) hr
  have hsplit : ∀ i, x i=z i+g i := by
    intro i
    dsimp [x,z,g]
    rw [map_sub,smul_sub]
    abel
  have hstep : ∀ i : Fin n, x i.succ=x i.castSucc-steps i • g i.castSucc := by
    intro i
    dsimp [x,g]
    rw [hupdate,map_sub,map_smul]
    module
  obtain ⟨D,hold,hsteps,hend,hsupport,hgrad⟩ := Moreau.append_supported_trace n Q x z g d steps hsplit hs hstep b
  refine ⟨hr,D,hsteps,hold,hend,hsupport,hgrad,fun i => ?_⟩
  exact Moreau.plane_value_of_supports _ hr _ _ _ (hsupport i)

theorem supported_trace_height (ε : ℝ) (hε : 0 < ε) (P : Profile (terminalAngle ε)) (hc : 1 ≤ P.r 0)
    (n : ℕ) (R : Fin n → Plane) (σ : ℝ) (hσ : 0 ≤ σ) (Z : Plane)
    (hr : ∀ r ∈ projectionRows n (fun i => arcProject ε hε P (R i)) σ Z, 0 ≤ r.2)
    (i : Fin n) (horder : 0 ≤ (R i-arcProject ε hε P (R i)) 0)
    (hs : Moreau.Supports (Moreau.planeEpigraph _ hr)
      (Z+σ • reflect (R i-arcProject ε hε P (R i)))
      (σ^2*inner ℝ (arcProject ε hε P (R i)) (R i-arcProject ε hε P (R i)))
      (σ • reflect (arcProject ε hε P (R i)))) :
    σ*max ((Z+σ • reflect (R i-arcProject ε hε P (R i))) 0-Z 0) 0 ≤
      Moreau.planeMaximum (projectionRows n (fun i => arcProject ε hε P (R i)) σ Z)
        (Z+σ • reflect (R i-arcProject ε hε P (R i))) := by
  rw [Moreau.plane_value_of_supports _ hr _ _ _ hs]
  have hh := projection_height ε hε P hc (R i)
  have hm := mul_le_mul_of_nonneg_left hh (sq_nonneg σ)
  have he : (Z+σ • reflect (R i-arcProject ε hε P (R i))) 0-Z 0=
      σ*(R i-arcProject ε hε P (R i)) 0 := by
    change Z 0+σ*(R i-arcProject ε hε P (R i)) 0-Z 0=_
    ring
  rw [he,max_eq_left (mul_nonneg hσ horder)]
  nlinarith

end
end SilverAudit.Arc
