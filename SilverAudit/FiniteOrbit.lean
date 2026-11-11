-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TrajectoryData

namespace SilverAudit.Trajectory
open SignedPhase
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def orbit (n : ℕ) (steps : Fin n → ℝ) (grad : E → E) (x : E) (t : Fin (n+1)) : E :=
  run ((List.ofFn steps).take t.val) grad x

theorem orbit_zero (n : ℕ) (steps : Fin n → ℝ) (grad : E → E) (x : E) : orbit n steps grad x 0=x := by
  simp [orbit,run]

theorem orbit_succ (n : ℕ) (steps : Fin n → ℝ) (grad : E → E) (x : E) (t : Fin n) :
    orbit n steps grad x t.succ=orbit n steps grad x t.castSucc-steps t • grad (orbit n steps grad x t.castSucc) := by
  unfold orbit
  have ht : t.val < (List.ofFn steps).length := by simpa using t.isLt
  rw [Fin.val_succ,List.take_succ_eq_append_getElem ht,run_append]
  simp only [List.getElem_ofFn,run,List.foldl_cons,List.foldl_nil]
  rfl

theorem orbit_last (n : ℕ) (steps : Fin n → ℝ) (grad : E → E) (x : E) :
    orbit n steps grad x (Fin.last n)=run (List.ofFn steps) grad x := by
  simp only [orbit,Fin.val_last]
  rw [List.take_of_length_le (by simp)]

variable [ProperSpace E]
def actualData (n : ℕ) (steps : Fin n → ℝ) (P : Moreau.Epigraph E) (x : E) : Data E n :=
  Data.ofSupports n P (orbit n steps (Moreau.gradient P) x)
    (fun t => Moreau.proximal P (orbit n steps (Moreau.gradient P) x t))
    (fun t => Moreau.gradient P (orbit n steps (Moreau.gradient P) x t))
    (fun t => (Moreau.minimizingPair P (orbit n steps (Moreau.gradient P) x t)).2) steps
    (fun t => by dsimp [Moreau.gradient]; abel)
    (fun t => orbit_succ n steps _ x t) (fun t => Moreau.minimizingPair_supports P _)

end
end SilverAudit.Trajectory
