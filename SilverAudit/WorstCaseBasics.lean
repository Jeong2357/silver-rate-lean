-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.Problem
import SilverAudit.FiniteQuadratic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace SilverAudit.Problem
open Set
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem quadratic_hasGradientAt (s : ℝ) (x : E) :
    HasGradientAt (fun y : E => (s/2)*‖y‖^2) (s • x) x := by
  apply hasGradientAt_iff_hasFDerivAt.mpr
  have he : (s/2) • (2 • innerSL ℝ x)=InnerProductSpace.toDual ℝ E (s • x) := by
    ext y
    simp only [ContinuousLinearMap.smul_apply,InnerProductSpace.toDual_apply_apply,
      innerSL_apply_apply,smul_eq_mul]
    rw [real_inner_smul_left]
    ring
  simpa only [he] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (s/2)

theorem quadratic_convex (s : ℝ) (hs : 0 ≤ s) :
    ConvexOn ℝ univ (fun y : E => (s/2)*‖y‖^2) :=
  ((convexOn_norm convex_univ).pow (fun _ _ => norm_nonneg _) 2).smul (by positivity)

theorem quadratic_lipschitz (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) (x y : E) :
    ‖s • x-s • y‖ ≤ ‖x-y‖ := by
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs]
  exact mul_le_of_le_one_left (norm_nonneg _) hs1

theorem quadratic_run (s : ℝ) (h : List ℝ) (x : E) :
    h.foldl (fun y a => y-a • (s • y)) x=FiniteHorizon.quadraticTrajectory s h • x := by
  induction h generalizing x with
  | nil => simp [FiniteHorizon.quadraticTrajectory]
  | cons a h ih =>
    rw [List.foldl_cons,ih]
    simp only [FiniteHorizon.quadraticTrajectory]
    module

theorem realized_le_worstCase (h : List ℝ) (r : ℝ) (hr : r ∈ realizedErrors h) :
    ENNReal.ofReal r ≤ worstCase h :=
  le_iSup (fun x : realizedErrors h => ENNReal.ofReal x.val) ⟨r,hr⟩

theorem quadratic_realized (h : List ℝ) (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    s*FiniteHorizon.quadraticTrajectory s h^2 ∈ realizedErrors h := by
  let x : Space 0 := EuclideanSpace.single 0 1
  have hx : ‖x‖=1 := by simp [x]
  have hx0 : x ≠ 0 := by intro he; simpa [he] using hx
  refine ⟨0,(fun y => (s/2)*‖y‖^2),(fun y => s • y),x,0,
    ⟨quadratic_convex s hs,quadratic_hasGradientAt s,quadratic_lipschitz s hs hs1⟩,
    ?_,hx0,?_⟩
  · intro y
    simp only [norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    positivity
  · rw [iterate,quadratic_run]
    simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hx,one_pow,mul_one,norm_zero,
      zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,div_one]
    ring

theorem finite_horizon_lower_bound (n : ℕ) : ∃ c : ℝ, 0 < c ∧
    ∀ h : List ℝ, h.length=n → ENNReal.ofReal c ≤ worstCase h := by
  obtain ⟨c,hc,h⟩ := FiniteHorizon.finite_horizon_quadratic_bound n
  refine ⟨c,hc,fun steps hs => ?_⟩
  obtain ⟨s,hs,hs1,hbound⟩ := h steps hs
  exact (ENNReal.ofReal_le_ofReal hbound).trans
    (realized_le_worstCase steps _ (quadratic_realized steps s (by linarith) hs1))

theorem gradient_zero_at_min (f : E → ℝ) (g : E → E) (x : E)
    (hg : HasGradientAt f (g x) x) (hm : ∀ y, f x ≤ f y) : g x=0 := by
  have hmin : IsLocalMin f x := Filter.Eventually.of_forall hm
  have hd := hmin.hasFDerivAt_eq_zero hg.hasFDerivAt
  apply (InnerProductSpace.toDual ℝ E).injective
  simpa using hd

theorem smooth_upper_at_min (f : E → ℝ) (g : E → E) (x₀ xstar : E)
    (hg : ∀ x, HasGradientAt f (g x) x)
    (hL : ∀ x y, ‖g x-g y‖ ≤ ‖x-y‖) (hm : ∀ x, f xstar ≤ f x) :
    f x₀-f xstar ≤ ‖x₀-xstar‖^2/2 := by
  let v := x₀-xstar
  let line := fun t : ℝ => xstar+t • v
  let F := fun t : ℝ => f (line t)-(‖v‖^2/2)*t^2
  have hzero := gradient_zero_at_min f g xstar (hg xstar) hm
  have hline (t : ℝ) : HasDerivAt line v t := by
    simpa only [line,id_eq,one_smul] using ((hasDerivAt_id t).smul_const v).const_add xstar
  have hf (t : ℝ) : HasDerivAt F (inner ℝ (g (line t)) v-‖v‖^2*t) t := by
    have h := ((hg (line t)).hasFDerivAt.comp_hasDerivAt t (hline t)).sub
      (((hasDerivAt_id t).pow 2).const_mul (‖v‖^2/2))
    convert! h using 1
    simp only [InnerProductSpace.toDual_apply_apply,id_eq,pow_one]
    ring
  have hder (t : ℝ) (ht : t ∈ interior (Icc (0 : ℝ) 1)) : deriv F t ≤ 0 := by
    rw [(hf t).deriv]
    have ht0 : 0 ≤ t := (interior_subset ht).1
    have hl := hL (line t) xstar
    rw [hzero,sub_zero] at hl
    have he : line t-xstar=t • v := by dsimp [line]; abel
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht0] at hl
    have hinner := real_inner_le_norm (g (line t)) v
    have hmul := mul_le_mul_of_nonneg_right hl (norm_nonneg v)
    nlinarith
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) 1)
    (continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)).continuousOn
    (fun t _ => (hf t).differentiableAt.differentiableWithinAt) hder
  have h := hanti (by simp : (0 : ℝ) ∈ Icc (0 : ℝ) 1)
    (by simp : (1 : ℝ) ∈ Icc (0 : ℝ) 1) zero_le_one
  dsimp [F,line,v] at h
  simp only [one_smul,zero_smul,add_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,
    one_pow,mul_one,add_sub_cancel] at h
  linarith

theorem worstCase_nil : worstCase []=1 := by
  apply le_antisymm
  · apply iSup_le
    intro r
    obtain ⟨m,f,g,x₀,xstar,hf,hm,hx,he⟩ := r.property
    rw [he]
    apply (ENNReal.ofReal_le_one).mpr
    have hu := smooth_upper_at_min f g x₀ xstar hf.2.1 hf.2.2 hm
    have hnorm : 0 < ‖x₀-xstar‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
    change 2*(f x₀-f xstar)/‖x₀-xstar‖^2 ≤ 1
    apply (div_le_iff₀ hnorm).mpr
    linarith
  · simpa [FiniteHorizon.quadraticTrajectory] using
      realized_le_worstCase [] _ (quadratic_realized [] 1 (by norm_num) le_rfl)

end
end SilverAudit.Problem
