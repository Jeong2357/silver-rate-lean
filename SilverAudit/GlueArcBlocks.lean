-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GluePhaseRun

namespace SilverAudit.Glue
open Set
noncomputable section
set_option maxHeartbeats 800000

/-- A local arc with its actual potential, finite trajectory, and checkpoint. -/
structure ArcBlock where
  n : ℕ
  data : Trajectory.Data Arc.Plane n
  ψ : Arc.Plane → ℝ
  continuous : Continuous ψ
  convex : ConvexOn ℝ univ ψ
  nonnegative : ∀ x, 0 ≤ ψ x
  D : ℝ
  b : ℝ
  τ : ℝ
  denominator_positive : 0 < D
  checkpoint_large : 1 < b
  shift_nonnegative : 0 ≤ τ
  initial : data.x 0=Arc.vec 1 0
  checkpoint : (data.x (Fin.last n)) 1=τ+(b-1)/D
  value : ∀ t, ψ (data.z t)=data.d t
  support : ∀ t w, data.d t+inner ℝ (data.g t) (w-data.z t) ≤ ψ w
  region : ∀ t : Fin n, 0 ≤ (data.z t.castSucc) 0 ∧ (data.z t.castSucc) 1 ≤ τ
  zero_quadrant : ∀ x, x 0 ≤ 0 → 0 ≤ x 1 → ψ x=0
  flat_lower : ∀ a b, ψ (Arc.vec a τ) ≤ ψ (Arc.vec a b)
  flat_equal : ∀ a b, τ ≤ b → ψ (Arc.vec a b)=ψ (Arc.vec a τ)

/-- Instantiation by the already proved local arc lemma, without a new oracle. -/
def localBlock (ε : ℝ) (n : ℕ) (steps : Fin n → ℝ) (b D X₀ W₀ W c : ℝ)
    (A : Arc.LocalWitness ε n steps b D X₀ W₀ W c) (hD : 0 < D) (hb : 1 < b) (hW : 0 ≤ W₀) : ArcBlock where
  n := n+1
  data := A.data
  ψ := Moreau.planeMaximum A.rows
  continuous := Moreau.planeMaximum_continuous A.rows
  convex := Moreau.planeMaximum_convex A.rows
  nonnegative := Moreau.planeMaximum_nonnegative A.rows
  D := D
  b := b
  τ := W₀/D
  denominator_positive := hD
  checkpoint_large := hb
  shift_nonnegative := div_nonneg hW hD.le
  initial := A.initial
  checkpoint := A.checkpoint
  value t := Moreau.plane_value_of_supports A.rows A.offsets _ _ _ (A.supported t)
  support t w := (A.supported t).2 (w,Moreau.planeMaximum A.rows w) (by change Moreau.planeMaximum A.rows w ≤ Moreau.planeMaximum A.rows w; rfl)
  region := A.queryRegion
  zero_quadrant := A.zeroRegion
  flat_lower a b := by
    obtain ⟨φ,hconv,hn,hlo,heq⟩ := A.horizontal
    rw [heq (Arc.vec a (W₀/D)) le_rfl]
    exact hlo (Arc.vec a b)
  flat_equal a b hb := by
    obtain ⟨φ,hconv,hn,hlo,heq⟩ := A.horizontal
    rw [heq (Arc.vec a b) hb,heq (Arc.vec a (W₀/D)) le_rfl]
    rfl

/-- The recurrence of amplitudes in the paper, with no assumed positivity. -/
def amplitudes (k : ℕ) (blocks : Fin k → ArcBlock) : Fin (k+1) → ℝ :=
  Fin.induction 1 (fun i a => a*((blocks i).b-1)/(blocks i).D)

theorem amplitudes_zero (k : ℕ) (blocks : Fin k → ArcBlock) : amplitudes k blocks 0=1 := rfl

theorem amplitudes_succ (k : ℕ) (blocks : Fin k → ArcBlock) (i : Fin k) :
    amplitudes k blocks i.succ=amplitudes k blocks i.castSucc*((blocks i).b-1)/(blocks i).D := by
  simp [amplitudes,Fin.induction,Fin.induction.go]

theorem amplitudes_positive (k : ℕ) (blocks : Fin k → ArcBlock) (i : Fin (k+1)) : 0 < amplitudes k blocks i := by
  induction i using Fin.induction with
  | zero => rw [amplitudes_zero]; exact zero_lt_one
  | succ i ih =>
    rw [amplitudes_succ]
    exact div_pos (mul_pos ih (sub_pos.mpr (blocks i).checkpoint_large)) (blocks i).denominator_positive

def shifts (k : ℕ) (blocks : Fin k → ArcBlock) : Fin (k+1) → ℝ :=
  Fin.cases 0 (fun i => amplitudes k blocks i.castSucc*(blocks i).τ)

theorem shifts_zero (k : ℕ) (blocks : Fin k → ArcBlock) : shifts k blocks 0=0 := rfl

theorem shifts_succ (k : ℕ) (blocks : Fin k → ArcBlock) (i : Fin k) :
    shifts k blocks i.succ=amplitudes k blocks i.castSucc*(blocks i).τ := by simp [shifts]

theorem shifts_nonnegative (k : ℕ) (blocks : Fin k → ArcBlock) (i : Fin (k+1)) : 0 ≤ shifts k blocks i := by
  induction i using Fin.cases with
  | zero => rw [shifts_zero]
  | succ i => rw [shifts_succ]; exact mul_nonneg (amplitudes_positive k blocks _).le (blocks i).shift_nonnegative

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def chainFromBlocks (k : ℕ) (blocks : Fin k → ArcBlock) (P : Moreau.SplitSpace F → ℝ)
    (hc : Continuous P) (hv : ConvexOn ℝ univ P) (hn : ∀ x, 0 ≤ P x)
    (hz : ∀ a, a ≤ 0 → P (WithLp.toLp 2 (a,0))=0) : Chain k F where
  A := amplitudes k blocks
  B := shifts k blocks
  positive := amplitudes_positive k blocks
  shift_nonnegative := shifts_nonnegative k blocks
  ψ i := (blocks i).ψ
  continuous i := (blocks i).continuous
  convex i := (blocks i).convex
  nonnegative i := (blocks i).nonnegative
  zero_quadrant i := (blocks i).zero_quadrant
  τ i := (blocks i).τ
  next_shift := shifts_succ k blocks
  flat_lower i := (blocks i).flat_lower
  flat_equal i := (blocks i).flat_equal
  tail := P
  tail_continuous := hc
  tail_convex := hv
  tail_nonnegative := hn
  tail_zero := hz

end
end SilverAudit.Glue
