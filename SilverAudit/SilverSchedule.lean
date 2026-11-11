-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.SilverGluingAlgebra

namespace SilverAudit.SilverUpper
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
set_option maxHeartbeats 5000000

/-- Recursive form of the silver schedule; the middle step is
1 + rho^(k-1), written without negative natural exponents. -/
def bridge (k : ℕ) : ℝ := 1+(Silver.rho-2)*Silver.rho^k

def schedule : ℕ → List ℝ
  | 0 => []
  | k+1 => schedule k++bridge k::schedule k

theorem bridge_positive (k : ℕ) : 0<bridge k := by
  dsimp only [bridge]
  have hh : 0<Silver.rho-2 := sub_pos.mpr Silver.rho_bounds.1
  exact add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg hh.le (pow_pos Silver.rho_positive k).le)

theorem schedule_nonnegative (k : ℕ) : ∀ r ∈ schedule k,0 ≤ r := by
  induction k with
  | zero => simp [schedule]
  | succ k ih =>
    intro r hr
    simp only [schedule,List.mem_append,List.mem_cons] at hr
    rcases hr with hr | (hr | hr)
    · exact ih r hr
    · exact hr ▸ (bridge_positive k).le
    · exact ih r hr

theorem schedule_sum (k : ℕ) : (schedule k).sum=Silver.rho^k-1 := by
  induction k with
  | zero => simp [schedule]
  | succ k ih => simp only [schedule,List.sum_append,List.sum_cons,ih,bridge,pow_succ]; ring

theorem schedule_length (k : ℕ) : (schedule k).length=2^k-1 := by
  induction k with
  | zero => simp [schedule]
  | succ k ih =>
    simp only [schedule,List.length_append,List.length_cons,ih,pow_succ]
    have hp : 1 ≤ 2^k := Nat.one_le_pow k 2 (by norm_num)
    omega

theorem potential_gluing (h : List ℝ) (q : ℝ) (f : E → ℝ) (g : E → E) (o x : E)
    (hsum : h.sum=q-1) :
    let α := 1+(Silver.rho-2)*q
    let a := run h g x
    let y := a-α • g a
    let b := run h g y
    potential (h++α::h) (Silver.rho*q) f g o x=
      potential h q f g o x+Silver.rho^2*potential h q f g o y+
        Silver.rho*pairBudget h f g o y a b+
        Silver.rho*cocoercivity f g a b+q*cocoercivity f g b a := by
  dsimp only
  have hh :=
    (gluing_algebra q x (run h g x)
      (run h g (run h g x-(1+(Silver.rho-2)*q) • g (run h g x))) o
      (g (run h g x))
      (g (run h g (run h g x-(1+(Silver.rho-2)*q) • g (run h g x))))
      (f (run h g x))
      (f (run h g (run h g x-(1+(Silver.rho-2)*q) • g (run h g x))))
      (energy h f g o x)
      (energy h f g o (run h g x-(1+(Silver.rho-2)*q) • g (run h g x))))
  simp only [potential,run_append,energy_append,energy,run,List.foldl_append,List.foldl_cons,
    pairBudget,cocoercivity,hsum] at hh ⊢
  linear_combination hh

/-- The full recursive certificate, proved for every trajectory from the
nonnegative two-point smooth-convex inequalities. No cited rate is assumed. -/
theorem silver_potential_nonnegative (k : ℕ) (f : E → ℝ) (g : E → E) (o : E)
    (hQ : ∀ a b,0 ≤ cocoercivity f g a b) (x : E) :
    0 ≤ potential (schedule k) (Silver.rho^k) f g o x := by
  induction k generalizing x with
  | zero => simp [schedule,potential,run,energy]
  | succ k ih =>
    rw [schedule,show Silver.rho^(k+1)=Silver.rho*Silver.rho^k by ring]
    have hh := potential_gluing (schedule k) (Silver.rho^k) f g o x (schedule_sum k)
    change potential (schedule k++bridge k::schedule k) (Silver.rho*Silver.rho^k) f g o x=_ at hh
    rw [hh]
    have hP := pairBudget_nonnegative (schedule k) f g o
      (run (schedule k) g x-bridge k • g (run (schedule k) g x))
      (run (schedule k) g x)
      (run (schedule k) g (run (schedule k) g x-bridge k • g (run (schedule k) g x)))
      (schedule_nonnegative k) hQ
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (ih x)
      (mul_nonneg (sq_nonneg _) (ih _)))
      (mul_nonneg Silver.rho_positive.le hP))
      (mul_nonneg Silver.rho_positive.le (hQ _ _)))
      (mul_nonneg (pow_pos Silver.rho_positive k).le (hQ _ _))

end
end SilverAudit.SilverUpper
