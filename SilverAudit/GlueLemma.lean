-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GlueFirstBounds
import SilverAudit.TrajectoryIsometry

namespace SilverAudit.Glue
open Set
noncomputable section
set_option maxHeartbeats 800000
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {k N : ℕ}

def Realizes (blocks : Fin k → ArcBlock) (D : Trajectory.Data (Moreau.SplitSpace F) N)
    (S : Moreau.Epigraph (Space k F)) : Prop :=
  (∀ i : Fin k, ∀ t : Fin ((blocks i).n+1),
    pairMap k i (SignedPhase.run (blockPrefix blocks i.castSucc++(List.ofFn (blocks i).data.steps).take t.val)
      (Moreau.gradient S) (chainBasis k 0))=
      Arc.vec (shifts k blocks i.castSucc) 0+amplitudes k blocks i.castSucc • (blocks i).data.x t) ∧
  ∀ t : Fin (N+1),
    let x := SignedPhase.run (blockPrefix blocks (Fin.last k)++(List.ofFn D.steps).take t.val)
      (Moreau.gradient S) (chainBasis k 0)
    tailMap k x=WithLp.toLp 2 (shifts k blocks (Fin.last k),0)+amplitudes k blocks (Fin.last k) • D.x t ∧
    (amplitudes k blocks (Fin.last k))^2*(D.d t+‖D.g t‖^2/2) ≤ Moreau.envelope S x

theorem blockPrefix_first (hk : 1 ≤ k) (blocks : Fin k → ArcBlock) :
    ∃ rest : List ℝ, blockPrefix blocks (Fin.last k)=List.ofFn (blocks ⟨0,by omega⟩).data.steps++rest := by
  cases k with
  | zero => omega
  | succ k =>
    refine ⟨(List.ofFn (fun i : Fin k => List.ofFn (blocks i.succ).data.steps)).flatten,?_⟩
    unfold blockPrefix
    rw [Fin.val_last,List.take_of_length_le (by simp),List.ofFn_succ,List.flatten_cons]
    rfl

/-- The optional first-arc part of the gluing lemma, with the same actual
potential realizing all phases and the entire suffix. -/
theorem glue_frozen (hk : 1 ≤ k) (blocks : Fin k → ArcBlock)
    (D : Trajectory.Data (Moreau.SplitSpace F) N)
    (hz : ∀ t, 0 ≤ (D.z t).ofLp.1) (hg : ∀ t, 0 ≤ (D.g t).ofLp.1)
    (hstart : D.x 0=WithLp.toLp 2 (1,0))
    (ell δ c Z : ℝ) (hbounds : FirstBounds (blocks ⟨0,by omega⟩) ell δ c Z) :
    ∃ S : Moreau.Epigraph (Space k F), Realizes blocks D S ∧
      ∀ t : ℕ, SourceInterface S δ c Z
        (SignedPhase.run ((blockPrefix blocks (Fin.last k)++List.ofFn D.steps).take t)
          (Moreau.gradient S) (chainBasis k 0)) := by
  let C := chainFromBlocks k blocks (Moreau.planeMaximum D.rows)
    (Moreau.planeMaximum_continuous D.rows) (Moreau.planeMaximum_convex D.rows)
    (Moreau.planeMaximum_nonnegative D.rows) (D.rows_zero_negative_axis hg)
  have hs (t : Fin (N+1)) : C.tail (D.z t)=D.d t ∧
      ∀ w, D.d t+inner ℝ (D.g t) (w-D.z t) ≤ C.tail w :=
    (Moreau.plane_supports_iff D.rows D.rows_nonnegative _ _ _).mp (D.rows_support t)
  have hquery (i : Fin k) (t : Fin (blocks i).n) (hi : i.val=0) :
      ell ≤ C.A i.castSucc*((blocks i).data.z t.castSucc) 1 := by
    have he : i=(⟨0,Nat.lt_of_lt_of_le Nat.zero_lt_one hk⟩ : Fin k) := Fin.ext hi
    subst i
    change ell ≤ amplitudes k blocks 0*((blocks ⟨0,by omega⟩).data.z t.castSucc) 1
    rw [amplitudes_zero,one_mul]
    exact hbounds.query_floor t
  have htrajectory := chain_trajectory C hk blocks rfl rfl (fun _ => rfl) (fun _ => rfl)
    ell hbounds.floor_nonpositive hquery N D hs hz hstart
  refine ⟨C.epigraph hk ell hbounds.floor_nonpositive,htrajectory,?_⟩
  obtain ⟨rest,hrest⟩ := blockPrefix_first hk blocks
  intro t
  rw [hrest,List.append_assoc]
  exact C.first_block_interface hk ell δ c Z (blocks ⟨0,by omega⟩) hbounds
    (amplitudes_zero k blocks) (shifts_zero k blocks) rfl rfl (rest++List.ofFn D.steps) t

end
end SilverAudit.Glue
