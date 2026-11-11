-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GlueSuffixGradient
import SilverAudit.FiniteOrbit

namespace SilverAudit.Glue.Chain
open Set
noncomputable section
set_option maxHeartbeats 800000
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {k : ℕ} (C : Chain k F)

theorem active_orbit (hk : 1 ≤ k) (ell : ℝ) (hell : ell ≤ 0) (i : Fin k)
    (n : ℕ) (D : Trajectory.Data Arc.Plane n)
    (hs : ∀ t : Fin n, C.ψ i (D.z t.castSucc)=D.d t.castSucc ∧
      ∀ w, D.d t.castSucc+inner ℝ (D.g t.castSucc) (w-D.z t.castSucc) ≤ C.ψ i w)
    (hu : ∀ t : Fin n, 0 ≤ (D.z t.castSucc) 0 ∧ (D.z t.castSucc) 1 ≤ C.τ i)
    (hquery : ∀ t : Fin n, i.val=0 → ell ≤ C.A i.castSucc*(D.z t.castSucc) 1)
    (x : Space k F) (hx : pairMap k i x=Arc.vec (C.B i.castSucc) 0+C.A i.castSucc • D.x 0)
    (hzero : ∀ j : Fin (k+1), i.val+1 < j.val → x.ofLp.1 j=0) (htail : x.ofLp.2=0) :
    ∀ t : Fin (n+1),
      pairMap k i (Trajectory.orbit n D.steps (Moreau.gradient (C.epigraph hk ell hell)) x t)=
        Arc.vec (C.B i.castSucc) 0+C.A i.castSucc • D.x t ∧
      (∀ j : Fin (k+1), i.val+1 < j.val →
        (Trajectory.orbit n D.steps (Moreau.gradient (C.epigraph hk ell hell)) x t).ofLp.1 j=0) ∧
      (Trajectory.orbit n D.steps (Moreau.gradient (C.epigraph hk ell hell)) x t).ofLp.2=0 := by
  intro t
  induction t using Fin.induction with
  | zero => simpa only [Trajectory.orbit_zero] using And.intro hx (And.intro hzero htail)
  | succ t ih =>
    have hxq := ih.1
    rw [D.split t.castSucc] at hxq
    obtain ⟨hg,hgz,hgt⟩ := C.active_gradient hk ell hell i
      (Trajectory.orbit n D.steps (Moreau.gradient (C.epigraph hk ell hell)) x t.castSucc)
      (D.z t.castSucc) (D.g t.castSucc) (D.d t.castSucc) (hs t).1 (hs t).2 hxq
      (hu t).1 (hu t).2 ih.2.1 ih.2.2 (hquery t)
    rw [Trajectory.orbit_succ]
    refine ⟨?_,?_,?_⟩
    · rw [map_sub,map_smul,hg,ih.1,D.update]
      module
    · intro j hj
      change (Trajectory.orbit n D.steps (Moreau.gradient (C.epigraph hk ell hell)) x t.castSucc).ofLp.1 j-
        D.steps t*(Moreau.gradient (C.epigraph hk ell hell)
          (Trajectory.orbit n D.steps (Moreau.gradient (C.epigraph hk ell hell)) x t.castSucc)).ofLp.1 j=0
      rw [ih.2.1 j hj,hgz j hj,mul_zero,sub_self]
    · change (Trajectory.orbit n D.steps (Moreau.gradient (C.epigraph hk ell hell)) x t.castSucc).ofLp.2-
        D.steps t • (Moreau.gradient (C.epigraph hk ell hell)
          (Trajectory.orbit n D.steps (Moreau.gradient (C.epigraph hk ell hell)) x t.castSucc)).ofLp.2=0
      rw [ih.2.2,hgt,smul_zero,sub_self]

theorem suffix_orbit (hk : 1 ≤ k) (ell : ℝ) (hell : ell ≤ 0)
    (n : ℕ) (D : Trajectory.Data (Moreau.SplitSpace F) n)
    (hs : ∀ t, C.tail (D.z t)=D.d t ∧ ∀ w, D.d t+inner ℝ (D.g t) (w-D.z t) ≤ C.tail w)
    (hu : ∀ t, 0 ≤ (D.z t).ofLp.1)
    (x : Space k F) (hx : tailMap k x=WithLp.toLp 2 (C.B (Fin.last k),0)+C.A (Fin.last k) • D.x 0) :
    (∀ t : Fin (n+1), tailMap k (Trajectory.orbit n D.steps (Moreau.gradient (C.epigraph hk ell hell)) x t)=
      WithLp.toLp 2 (C.B (Fin.last k),0)+C.A (Fin.last k) • D.x t) ∧
    ∀ t : Fin (n+1), (C.A (Fin.last k))^2*(D.d t+‖D.g t‖^2/2) ≤
      Moreau.envelope (C.epigraph hk ell hell) (Trajectory.orbit n D.steps (Moreau.gradient (C.epigraph hk ell hell)) x t) := by
  have halign : ∀ t : Fin (n+1), tailMap k (Trajectory.orbit n D.steps (Moreau.gradient (C.epigraph hk ell hell)) x t)=
      WithLp.toLp 2 (C.B (Fin.last k),0)+C.A (Fin.last k) • D.x t := by
    intro t
    induction t using Fin.induction with
    | zero => simpa only [Trajectory.orbit_zero] using hx
    | succ t ih =>
      have hxq := ih
      rw [D.split t.castSucc] at hxq
      have hg := (C.suffix_gradient_value hk ell hell _ _ _ _ (hs t.castSucc).1 (hs t.castSucc).2 hxq (hu t.castSucc)).1
      rw [Trajectory.orbit_succ,map_sub,map_smul,hg,ih,D.update]
      module
  refine ⟨halign,fun t => ?_⟩
  have hxq := halign t
  rw [D.split t] at hxq
  exact (C.suffix_gradient_value hk ell hell _ _ _ _ (hs t).1 (hs t).2 hxq (hu t)).2

end
end SilverAudit.Glue.Chain
