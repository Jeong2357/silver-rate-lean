-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TrajectoryData
import Mathlib.Data.Fin.Tuple.Basic

namespace SilverAudit.Moreau
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- A final signed checkpoint can always be completed by the actual unique
Moreau minimizer, preserving all previous supporting data. -/
theorem append_supported_trace (n : ℕ) (P : Epigraph E)
    (x z g : Fin (n+1) → E) (d : Fin (n+1) → ℝ) (steps : Fin n → ℝ)
    (hsplit : ∀ i, x i=z i+g i) (hsupport : ∀ i, Supports P (z i) (d i) (g i))
    (hupdate : ∀ i : Fin n, x i.succ=x i.castSucc-steps i • g i.castSucc) (b : ℝ) :
    ∃ D : Trajectory.Data E (n+1),
      (∀ i, D.x i.castSucc=x i ∧ D.z i.castSucc=z i ∧ D.g i.castSucc=g i ∧ D.d i.castSucc=d i) ∧
      D.steps=Fin.snoc steps b ∧
      D.x (Fin.last (n+1))=x (Fin.last n)-b • g (Fin.last n) ∧
      (∀ i, Supports P (D.z i) (D.d i) (D.g i)) ∧
      (∀ i, gradient P (D.x i)=D.g i ∧ envelope P (D.x i)=D.d i+‖D.g i‖^2/2) := by
  let y := x (Fin.last n)-b • g (Fin.last n)
  let X : Fin (n+2) → E := Fin.snoc x y
  let Z : Fin (n+2) → E := Fin.snoc z (proximal P y)
  let G : Fin (n+2) → E := Fin.snoc g (gradient P y)
  let V : Fin (n+2) → ℝ := Fin.snoc d (minimizingPair P y).2
  let H : Fin (n+1) → ℝ := Fin.snoc steps b
  have hxs : ∀ i, X i=Z i+G i := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [X,Z,G,Fin.snoc_last]
      dsimp [gradient]
      abel
    · simpa only [X,Z,G,Fin.snoc_castSucc] using hsplit j
  have hss : ∀ i, Supports P (Z i) (V i) (G i) := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Z,V,G,Fin.snoc_last] using minimizingPair_supports P y
    · simpa only [Z,V,G,Fin.snoc_castSucc] using hsupport j
  have hst : ∀ i : Fin (n+1), X i.succ=X i.castSucc-H i • G i.castSucc := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change X (Fin.last (n+1))=X (Fin.last n).castSucc-H (Fin.last n) • G (Fin.last n).castSucc
      simp only [X,H,G,Fin.snoc_last,Fin.snoc_castSucc]
      rfl
    · simpa only [X,H,G,← Fin.castSucc_succ,Fin.snoc_castSucc] using hupdate j
  let D := Trajectory.Data.ofSupports (n+1) P X Z G V H hxs hst hss
  refine ⟨D,?_,rfl,?_,hss,?_⟩
  · intro i
    change X i.castSucc=x i ∧ Z i.castSucc=z i ∧ G i.castSucc=g i ∧ V i.castSucc=d i
    simp only [X,Z,G,V,Fin.snoc_castSucc,and_self]
  · change X (Fin.last (n+1))=y
    simp only [X,Fin.snoc_last]
  · intro i
    have h := envelope_interpolates P (Z i) (G i) (V i) (hss i)
    rw [← hxs i] at h
    exact h

end
end SilverAudit.Moreau
