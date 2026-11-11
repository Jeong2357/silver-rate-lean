-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GlueBlockChain
import SilverAudit.TrajectoryPlanes

namespace SilverAudit.Glue
open Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 800000
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {k : ℕ}

def blockPrefix (blocks : Fin k → ArcBlock) (q : Fin (k+1)) : List ℝ :=
  ((List.ofFn (fun i => List.ofFn (blocks i).data.steps)).take q.val).flatten

def queryFloor (C : Chain k F) (blocks : Fin k → ArcBlock) : ℝ :=
  -(∑ i : Fin k, ∑ t : Fin (blocks i).n, max (-(C.A i.castSucc*((blocks i).data.z t.castSucc) 1)) 0)

theorem queryFloor_nonpositive (C : Chain k F) (blocks : Fin k → ArcBlock) : queryFloor C blocks ≤ 0 := by
  unfold queryFloor
  exact neg_nonpos.mpr (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun t _ => le_max_right _ _)))

theorem queryFloor_le (C : Chain k F) (blocks : Fin k → ArcBlock) (i : Fin k) (t : Fin (blocks i).n) :
    queryFloor C blocks ≤ C.A i.castSucc*((blocks i).data.z t.castSucc) 1 := by
  have h1 := Finset.single_le_sum (s := (Finset.univ : Finset (Fin (blocks i).n)))
    (f := fun t => max (-(C.A i.castSucc*((blocks i).data.z t.castSucc) 1)) 0)
    (fun t _ => le_max_right _ _) (Finset.mem_univ t)
  have h2 := Finset.single_le_sum (s := (Finset.univ : Finset (Fin k)))
    (f := fun i => ∑ t : Fin (blocks i).n, max (-(C.A i.castSucc*((blocks i).data.z t.castSucc) 1)) 0)
    (fun j _ => Finset.sum_nonneg (fun t _ => le_max_right _ _)) (Finset.mem_univ i)
  have h3 := le_max_left (-(C.A i.castSucc*((blocks i).data.z t.castSucc) 1)) 0
  unfold queryFloor
  linarith

/-- Full trajectory and suffix value statements for the explicit chain potential.
The supporting-plane suffix replacement is instantiated in `glue_exists`. -/
theorem chain_trajectory (C : Chain k F) (hk : 1 ≤ k) (blocks : Fin k → ArcBlock)
    (hA : C.A=amplitudes k blocks) (hB : C.B=shifts k blocks)
    (hψ : ∀ i, C.ψ i=(blocks i).ψ) (hτ : ∀ i, C.τ i=(blocks i).τ)
    (ell : ℝ) (hell : ell ≤ 0)
    (hquery : ∀ i : Fin k, ∀ t : Fin (blocks i).n, i.val=0 →
      ell ≤ C.A i.castSucc*((blocks i).data.z t.castSucc) 1)
    (N : ℕ) (D : Trajectory.Data (Moreau.SplitSpace F) N)
    (hs : ∀ t, C.tail (D.z t)=D.d t ∧ ∀ w, D.d t+inner ℝ (D.g t) (w-D.z t) ≤ C.tail w)
    (hu : ∀ t, 0 ≤ (D.z t).ofLp.1) (hstart : D.x 0=WithLp.toLp 2 (1,0)) :
    (∀ i : Fin k, ∀ t : Fin ((blocks i).n+1),
      pairMap k i (SignedPhase.run (blockPrefix blocks i.castSucc++(List.ofFn (blocks i).data.steps).take t.val)
        (Moreau.gradient (C.epigraph hk ell hell)) (chainBasis k 0))=
          Arc.vec (C.B i.castSucc) 0+C.A i.castSucc • (blocks i).data.x t) ∧
    ∀ t : Fin (N+1),
      let x := SignedPhase.run (blockPrefix blocks (Fin.last k)++(List.ofFn D.steps).take t.val)
        (Moreau.gradient (C.epigraph hk ell hell)) (chainBasis k 0)
      tailMap k x=WithLp.toLp 2 (C.B (Fin.last k),0)+C.A (Fin.last k) • D.x t ∧
      (C.A (Fin.last k))^2*(D.d t+‖D.g t‖^2/2) ≤ Moreau.envelope (C.epigraph hk ell hell) x := by
  obtain ⟨hstates,hlocal⟩ := block_chain C hk ell hell blocks hA hB hψ hτ hquery
  have hx : tailMap k (checkpoints blocks (Moreau.gradient (C.epigraph hk ell hell)) (Fin.last k))=
      WithLp.toLp 2 (C.B (Fin.last k),0)+C.A (Fin.last k) • D.x 0 := by
    rw [hstart]
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change (checkpoints blocks (Moreau.gradient (C.epigraph hk ell hell)) (Fin.last k)).ofLp.1 (Fin.last k)=_
      change (checkpoints blocks (Moreau.gradient (C.epigraph hk ell hell)) (Fin.last k)).ofLp.1 (Fin.last k)=
        C.B (Fin.last k)+C.A (Fin.last k)*1
      simpa only [mul_one] using (hstates (Fin.last k)).1
    · change (checkpoints blocks (Moreau.gradient (C.epigraph hk ell hell)) (Fin.last k)).ofLp.2=_
      simpa using (hstates (Fin.last k)).2.2
  obtain ⟨hsuffix,hvalues⟩ := C.suffix_orbit hk ell hell N D hs hu _ hx
  constructor
  · intro i t
    rw [SignedPhase.run_append]
    change pairMap k i (Trajectory.orbit (blocks i).n (blocks i).data.steps _
      (SignedPhase.run (blockPrefix blocks i.castSucc) _ _) t)=_
    rw [blockPrefix,checkpoints_follow]
    exact hlocal i t
  · intro t
    dsimp only
    rw [SignedPhase.run_append]
    change tailMap k (Trajectory.orbit N D.steps _
      (SignedPhase.run (blockPrefix blocks (Fin.last k)) _ _) t)=_ ∧ _
    rw [blockPrefix,checkpoints_follow]
    exact ⟨hsuffix t,hvalues t⟩

/-- Existence of a single actual closed convex potential for every collection
of local arcs and every compatible positive-source suffix. -/
theorem glue_exists (hk : 1 ≤ k) (blocks : Fin k → ArcBlock)
    (N : ℕ) (D : Trajectory.Data (Moreau.SplitSpace F) N)
    (hz : ∀ t, 0 ≤ (D.z t).ofLp.1) (hg : ∀ t, 0 ≤ (D.g t).ofLp.1)
    (hstart : D.x 0=WithLp.toLp 2 (1,0)) :
    ∃ S : Moreau.Epigraph (Space k F),
      (∀ i : Fin k, ∀ t : Fin ((blocks i).n+1),
        pairMap k i (SignedPhase.run (blockPrefix blocks i.castSucc++(List.ofFn (blocks i).data.steps).take t.val)
          (Moreau.gradient S) (chainBasis k 0))=
          Arc.vec (shifts k blocks i.castSucc) 0+amplitudes k blocks i.castSucc • (blocks i).data.x t) ∧
      (∀ t : Fin (N+1),
        let x := SignedPhase.run (blockPrefix blocks (Fin.last k)++(List.ofFn D.steps).take t.val)
          (Moreau.gradient S) (chainBasis k 0)
        tailMap k x=WithLp.toLp 2 (shifts k blocks (Fin.last k),0)+amplitudes k blocks (Fin.last k) • D.x t ∧
        (amplitudes k blocks (Fin.last k))^2*(D.d t+‖D.g t‖^2/2) ≤ Moreau.envelope S x) ∧
      ConvexOn ℝ univ (Moreau.envelope S) ∧
      (∀ x, HasGradientAt (Moreau.envelope S) (Moreau.gradient S x) x) ∧
      (∀ x y, ‖Moreau.gradient S x-Moreau.gradient S y‖ ≤ ‖x-y‖) := by
  let C := chainFromBlocks k blocks (Moreau.planeMaximum D.rows)
    (Moreau.planeMaximum_continuous D.rows) (Moreau.planeMaximum_convex D.rows)
    (Moreau.planeMaximum_nonnegative D.rows) (D.rows_zero_negative_axis hg)
  let ell := queryFloor C blocks
  have hell : ell ≤ 0 := queryFloor_nonpositive C blocks
  have hs (t : Fin (N+1)) : C.tail (D.z t)=D.d t ∧
      ∀ w, D.d t+inner ℝ (D.g t) (w-D.z t) ≤ C.tail w := by
    exact (Moreau.plane_supports_iff D.rows D.rows_nonnegative _ _ _).mp (D.rows_support t)
  have h := chain_trajectory C hk blocks rfl rfl (fun _ => rfl) (fun _ => rfl) ell hell
    (fun i t _ => queryFloor_le C blocks i t) N D hs hz hstart
  refine ⟨C.epigraph hk ell hell,h.1,h.2,Moreau.envelope_convex _,Moreau.envelope_hasGradientAt _,Moreau.gradient_lipschitz _⟩

end
end SilverAudit.Glue
