-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ShallowFallbackCost

namespace SilverAudit.Shallow
open Set SignedPhase SignedIntervals
noncomputable section
set_option maxHeartbeats 4200000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The frozen first arc and every prescribed later arc/suffix are
converted into one actual finite trajectory, with all source-height
bounds and the complete product lower bound retained. -/
theorem glued_frozen_data {k n : ℕ} (hk : 1 ≤ k) (blocks : Fin k → Glue.ArcBlock)
    (D : Trajectory.Data (Moreau.SplitSpace E) n)
    (hz : ∀ i,0 ≤ (D.z i).ofLp.1) (hg : ∀ i,0 ≤ (D.g i).ofLp.1)
    (hstart : D.x 0=WithLp.toLp 2 (1,0)) (ell F c Z : ℝ)
    (hfirst : Glue.FirstBounds (blocks ⟨0,by omega⟩) ell F c Z) :
    let h := Glue.blockPrefix blocks (Fin.last k)++List.ofFn D.steps
    ∃ Q : Trajectory.Data (Glue.Space k E) h.length,
      List.ofFn Q.steps=h ∧ Q.x 0=Glue.chainBasis k 0 ∧ ‖Q.x 0‖^2=1 ∧
      (∀ i,0 ≤ inner ℝ (Q.x 0) (Q.z i) ∧
        max (inner ℝ (Q.x 0) (Q.z i)-Z*‖Q.x 0‖^2) 0/F ≤ Q.d i ∧
        0 ≤ inner ℝ (Q.x 0) (Q.g i) ∧ inner ℝ (Q.x 0) (Q.g i) ≤ c/F) ∧
      (Glue.amplitudes k blocks (Fin.last k))^2*(D.d (Fin.last n)+‖D.g (Fin.last n)‖^2/2) ≤
        Q.d (Fin.last h.length)+‖Q.g (Fin.last h.length)‖^2/2 := by
  dsimp only
  let h := Glue.blockPrefix blocks (Fin.last k)++List.ofFn D.steps
  obtain ⟨S,hreal,hbounds⟩ := Glue.glue_frozen hk blocks D hz hg hstart ell F c Z hfirst
  let steps : Fin h.length → ℝ := fun i => h[i.val]
  have hsteps : List.ofFn steps=h := List.ofFn_getElem
  let Q := Trajectory.actualData h.length steps S (Glue.chainBasis k 0)
  have hQsteps : List.ofFn Q.steps=h := hsteps
  have hQ0 : Q.x 0=Glue.chainBasis k 0 := Trajectory.orbit_zero h.length steps (Moreau.gradient S) (Glue.chainBasis k 0)
  have hQnorm : ‖Q.x 0‖^2=1 := by rw [hQ0]; exact Glue.chainBasis_zero_norm_sq
  have htrace (i : Fin (h.length+1)) : Q.x i=run (h.take i.val) (Moreau.gradient S) (Glue.chainBasis k 0) := by
    change Trajectory.orbit h.length steps _ _ i=_
    unfold Trajectory.orbit
    rw [hsteps]
  refine ⟨Q,hQsteps,hQ0,hQnorm,?_,?_⟩
  · intro i
    have hb := hbounds i.val
    change Glue.SourceInterface S F c Z (run (h.take i.val) (Moreau.gradient S) (Glue.chainBasis k 0)) at hb
    rw [← htrace i] at hb
    rw [hQnorm,hQ0,Glue.chainBasis_inner,Glue.chainBasis_inner]
    change 0 ≤ (Moreau.proximal S (Q.x i)).ofLp.1 0 ∧
      max ((Moreau.proximal S (Q.x i)).ofLp.1 0-Z*1) 0/F ≤ (Moreau.minimizingPair S (Q.x i)).2 ∧
      0 ≤ (Moreau.gradient S (Q.x i)).ofLp.1 0 ∧ (Moreau.gradient S (Q.x i)).ofLp.1 0 ≤ c/F
    simpa only [Glue.SourceInterface,mul_one,div_eq_mul_inv,mul_comm] using hb
  · have he := (hreal.2 (Fin.last n)).2
    have hlast : Q.x (Fin.last h.length)=run h (Moreau.gradient S) (Glue.chainBasis k 0) := by
      rw [htrace,List.take_of_length_le (by simp)]
    have hfinal : run (Glue.blockPrefix blocks (Fin.last k)++(List.ofFn D.steps).take (Fin.last n).val)
        (Moreau.gradient S) (Glue.chainBasis k 0)=Q.x (Fin.last h.length) := by
      rw [Fin.val_last,List.take_of_length_le (by simp),hlast]
    rw [hfinal] at he
    have henergy : Moreau.envelope S (Q.x (Fin.last h.length))=
        Q.d (Fin.last h.length)+‖Q.g (Fin.last h.length)‖^2/2 := by
      change Moreau.objective (Q.x (Fin.last h.length)) (Moreau.minimizingPair S (Q.x (Fin.last h.length)))=_
      rfl
    rwa [henergy] at he

end
end SilverAudit.Shallow
