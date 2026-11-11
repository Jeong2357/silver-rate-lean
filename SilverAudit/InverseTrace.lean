-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TrajectoryData

namespace SilverAudit.InverseTrace
open Set SignedPhase SignedIntervals
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem exists_trace (D : Set E) (grad : E → E)
    (hinv : ∀ R ∈ D, ∀ a : ℝ, ∃ x ∈ D, x=R+a • grad x)
    (n : ℕ) (steps : Fin n → ℝ) (y : E) (hy : y ∈ D) :
    ∃ x : Fin (n+1) → E, (∀ i, x i ∈ D) ∧ x (Fin.last n)=y ∧
      ∀ i : Fin n, x i.succ=x i.castSucc-steps i • grad (x i.castSucc) := by
  induction n generalizing y with
  | zero => exact ⟨fun _ => y,fun _ => hy,rfl,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨x,hx,hend,hstep⟩ := ih (fun i => steps i.succ) y hy
    obtain ⟨x0,hx0,hupdate⟩ := hinv (x 0) (hx 0) (steps 0)
    refine ⟨Fin.cons x0 x,?_,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hx0
      · exact hx j
    · change x (Fin.last n)=y
      exact hend
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change x 0=x0-steps 0 • grad x0
        exact (eq_sub_iff_add_eq).mpr hupdate.symm
      · change x j.succ=x j.castSucc-steps j.succ • grad (x j.castSucc)
        exact hstep j

theorem run_zero (grad : E → E) (hzero : grad 0=0) (steps : List ℝ) : run steps grad 0=0 := by
  induction steps with
  | nil => rfl
  | cons a h ih => simpa only [run,List.foldl_cons,hzero,smul_zero,sub_zero] using ih

theorem trace_initial_nonzero (n : ℕ) (steps : Fin n → ℝ) (grad : E → E)
    (hzero : grad 0=0) (x : Fin (n+1) → E)
    (hstep : ∀ i : Fin n, x i.succ=x i.castSucc-steps i • grad (x i.castSucc))
    (hend : x (Fin.last n) ≠ 0) : x 0 ≠ 0 := by
  intro hz
  have h := run_trace n steps grad x hstep
  rw [hz,run_zero grad hzero] at h
  exact hend h.symm

/-- The initial horizontal position depends on the maximum signed prefix sum,
even when arbitrarily large negative steps occur. -/
theorem prefix_barrier_bound (n : ℕ) (steps : Fin n → ℝ) (x : Fin (n+1) → ℝ)
    (g : Fin n → ℝ) (cap c : ℝ) (hc : 0 ≤ c)
    (hstep : ∀ i : Fin n, x i.succ=x i.castSucc-steps i*g i)
    (hcap : ∀ i : Fin n, cap < x i.castSucc → g i=c)
    (hend : x (Fin.last n) ≤ cap) :
    x 0 ≤ cap+c*prefixMax (List.ofFn steps) := by
  induction n with
  | zero => simpa [prefixMax] using hend
  | succ n ih =>
    have ht := ih (fun i => steps i.succ) (fun i => x i.succ) (fun i => g i.succ)
      (fun i => hstep i.succ) (fun i => hcap i.succ) hend
    change x 1 ≤ cap+c*prefixMax (List.ofFn (fun i => steps i.succ)) at ht
    rw [List.ofFn_succ,prefixMax]
    by_cases hx : x 0 ≤ cap
    · exact hx.trans (le_add_of_nonneg_right (mul_nonneg hc (le_max_left _ _)))
    · have hg := hcap 0 (lt_of_not_ge hx)
      have hs := hstep 0
      change x 1=x 0-steps 0*g 0 at hs
      rw [hg] at hs
      have hm := le_max_right (0 : ℝ) (steps 0+prefixMax (List.ofFn (fun i => steps i.succ)))
      have hh := mul_le_mul_of_nonneg_left hm hc
      nlinarith

end
end SilverAudit.InverseTrace
