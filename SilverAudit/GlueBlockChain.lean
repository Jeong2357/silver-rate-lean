-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GlueArcBlocks

namespace SilverAudit.Glue
open Set
noncomputable section
set_option maxHeartbeats 800000
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {k : ℕ} (C : Chain k F)

def StartState (q : Fin (k+1)) (x : Space k F) : Prop :=
  x.ofLp.1 q=C.B q+C.A q ∧ (∀ j : Fin (k+1), q.val < j.val → x.ofLp.1 j=0) ∧ x.ofLp.2=0

theorem start_pair (i : Fin k) (x : Space k F) (hx : StartState C i.castSucc x) :
    pairMap k i x=Arc.vec (C.B i.castSucc) 0+C.A i.castSucc • Arc.vec 1 0 := by
  apply WithLp.ofLp_injective 2
  ext j
  fin_cases j
  · change x.ofLp.1 i.castSucc=C.B i.castSucc+C.A i.castSucc*1
    simpa only [mul_one] using hx.1
  · change x.ofLp.1 i.succ=0+C.A i.castSucc*0
    rw [hx.2.1 i.succ (by simp),mul_zero,add_zero]

theorem start_initial (hk : 1 ≤ k) (hA : C.A 0=1) (hB : C.B 0=0) :
    StartState C 0 (chainBasis (F := F) k 0) := by
  refine ⟨?_,?_,rfl⟩
  · simp [chainBasis,EuclideanSpace.single_apply,hA,hB]
  · intro j hj
    have he : j ≠ 0 := by intro h; subst j; simpa using hj
    simp [chainBasis,EuclideanSpace.single_apply,he]

theorem checkpoint_transition (i : Fin k) (B : ArcBlock)
    (hb : C.τ i=B.τ) (hA : C.A i.succ=C.A i.castSucc*(B.b-1)/B.D)
    (x : Space k F) (hx : pairMap k i x=Arc.vec (C.B i.castSucc) 0+C.A i.castSucc • B.data.x (Fin.last B.n))
    (hz : ∀ j : Fin (k+1), i.val+1 < j.val → x.ofLp.1 j=0) (ht : x.ofLp.2=0) :
    StartState C i.succ x := by
  refine ⟨?_,hz,ht⟩
  have hy := congrArg (fun v : Arc.Plane => v 1) hx
  change x.ofLp.1 i.succ=0+C.A i.castSucc*(B.data.x (Fin.last B.n)) 1 at hy
  rw [B.checkpoint,zero_add] at hy
  rw [hy,C.next_shift,hb,hA]
  ring

/-- Checkpoints of the actual gradient descent, one entire local arc at a time. -/
def checkpoints (blocks : Fin k → ArcBlock) (grad : Space k F → Space k F) : Fin (k+1) → Space k F :=
  Fin.induction (chainBasis k 0) (fun i x => SignedPhase.run (List.ofFn (blocks i).data.steps) grad x)

theorem checkpoints_zero (blocks : Fin k → ArcBlock) (grad : Space k F → Space k F) :
    checkpoints blocks grad 0=chainBasis k 0 := rfl

theorem checkpoints_succ (blocks : Fin k → ArcBlock) (grad : Space k F → Space k F) (i : Fin k) :
    checkpoints blocks grad i.succ=SignedPhase.run (List.ofFn (blocks i).data.steps) grad
      (checkpoints blocks grad i.castSucc) := by simp [checkpoints,Fin.induction,Fin.induction.go]

theorem block_chain (hk : 1 ≤ k) (ell : ℝ) (hell : ell ≤ 0) (blocks : Fin k → ArcBlock)
    (hA : C.A=amplitudes k blocks) (hB : C.B=shifts k blocks)
    (hψ : ∀ i, C.ψ i=(blocks i).ψ) (hτ : ∀ i, C.τ i=(blocks i).τ)
    (hquery : ∀ i : Fin k, ∀ t : Fin (blocks i).n, i.val=0 →
      ell ≤ C.A i.castSucc*((blocks i).data.z t.castSucc) 1) :
    (∀ q : Fin (k+1), StartState C q (checkpoints blocks (Moreau.gradient (C.epigraph hk ell hell)) q)) ∧
    ∀ i : Fin k, ∀ t : Fin ((blocks i).n+1),
      pairMap k i (Trajectory.orbit (blocks i).n (blocks i).data.steps (Moreau.gradient (C.epigraph hk ell hell))
        (checkpoints blocks (Moreau.gradient (C.epigraph hk ell hell)) i.castSucc) t)=
          Arc.vec (C.B i.castSucc) 0+C.A i.castSucc • (blocks i).data.x t := by
  have halign (i : Fin k) (x : Space k F) (hx : StartState C i.castSucc x) :=
    C.active_orbit hk ell hell i (blocks i).n (blocks i).data
      (fun t => by rw [hψ]; exact ⟨(blocks i).value t.castSucc,(blocks i).support t.castSucc⟩)
      (by rw [hτ]; exact (blocks i).region) (hquery i) x
      (by rw [(blocks i).initial]; exact start_pair C i x hx)
      (fun j hj => hx.2.1 j (by simp only [Fin.val_castSucc]; omega)) hx.2.2
  have hstart : ∀ q : Fin (k+1), StartState C q (checkpoints blocks (Moreau.gradient (C.epigraph hk ell hell)) q) := by
    intro q
    induction q using Fin.induction with
    | zero =>
      rw [checkpoints_zero]
      exact start_initial C hk (by rw [hA,amplitudes_zero]) (by rw [hB,shifts_zero])
    | succ i ih =>
      obtain ⟨hp,hz,ht⟩ := halign i _ ih (Fin.last (blocks i).n)
      rw [Trajectory.orbit_last] at hp hz ht
      rw [checkpoints_succ]
      apply checkpoint_transition C i (blocks i) (hτ i) _ _ hp hz ht
      rw [hA,amplitudes_succ]
  exact ⟨hstart,fun i t => (halign i _ (hstart i.castSucc) t).1⟩

/-- These checkpoints really are prefixes of the single concatenated schedule. -/
theorem checkpoints_follow (blocks : Fin k → ArcBlock) (grad : Space k F → Space k F) (q : Fin (k+1)) :
    SignedPhase.run ((List.ofFn (fun i => List.ofFn (blocks i).data.steps)).take q.val).flatten grad
      (chainBasis k 0)=checkpoints blocks grad q := by
  have h := SignedPhase.run_chain_prefix k (fun i => List.ofFn (blocks i).data.steps) grad
    (checkpoints blocks grad) (fun i => (checkpoints_succ blocks grad i).symm) q
  simpa only [checkpoints_zero] using h

end
end SilverAudit.Glue
