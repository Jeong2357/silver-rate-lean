-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.SmoothCocoercivity

namespace SilverAudit.SilverUpper
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
set_option maxHeartbeats 3000000

def run (h : List ℝ) (g : E → E) (x : E) : E :=
  h.foldl (fun z a => z-a • g z) x

def energy (h : List ℝ) (f : E → ℝ) (g : E → E) (o : E) (x : E) : ℝ :=
  match h with
  | [] => 0
  | a::rest => a*(2*f x-2*inner ℝ (g x) (x-o)+‖g x‖^2)+energy rest f g o (x-a • g x)

theorem run_append (h k : List ℝ) (g : E → E) (x : E) :
    run (h++k) g x=run k g (run h g x) := List.foldl_append

theorem energy_append (h k : List ℝ) (f : E → ℝ) (g : E → E) (o x : E) :
    energy (h++k) f g o x=energy h f g o x+energy k f g o (run h g x) := by
  induction h generalizing x with
  | nil => simp [energy,run]
  | cons a h ih =>
    simp only [List.cons_append,energy,run,List.foldl_cons]
    rw [ih]
    dsimp only [run]
    ring

def pairBudget (h : List ℝ) (f : E → ℝ) (g : E → E) (o x a b : E) : ℝ :=
  2*h.sum*(f a+f b)-2*energy h f g o x+
    2*inner ℝ (x-run h g x) (g a+g b-(a-o)-(b-o))-
    h.sum*(‖g a‖^2+‖g b‖^2)

theorem pairBudget_cons (r : ℝ) (h : List ℝ) (f : E → ℝ) (g : E → E) (o x a b : E) :
    pairBudget (r::h) f g o x a b=
      r*(cocoercivity f g a x+cocoercivity f g b x)+
        pairBudget h f g o (x-r • g x) a b := by
  dsimp only [pairBudget,energy,cocoercivity,run]
  rw [List.sum_cons,List.foldl_cons]
  have hvec : x-h.foldl (fun z a => z-a • g z) (x-r • g x)=
      r • g x+((x-r • g x)-h.foldl (fun z a => z-a • g z) (x-r • g x)) := by module
  rw [hvec]
  simp only [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,
    inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,real_inner_comm]
  ring

theorem pairBudget_nonnegative (h : List ℝ) (f : E → ℝ) (g : E → E) (o x a b : E)
    (hh : ∀ r ∈ h,0 ≤ r) (hQ : ∀ u v,0 ≤ cocoercivity f g u v) :
    0 ≤ pairBudget h f g o x a b := by
  induction h generalizing x with
  | nil => simp [pairBudget,energy,run]
  | cons r h ih =>
    rw [pairBudget_cons]
    exact add_nonneg (mul_nonneg (hh r (by simp)) (add_nonneg (hQ a x) (hQ b x)))
      (ih (x-r • g x) (fun s hs => hh s (by simp [hs])))

def potential (h : List ℝ) (q : ℝ) (f : E → ℝ) (g : E → E) (o x : E) : ℝ :=
  let y := run h g x
  ‖x-o‖^2-‖y-o‖^2-(q^2-q)*‖g y‖^2-2*(q-1)*f y+energy h f g o x

end
end SilverAudit.SilverUpper
