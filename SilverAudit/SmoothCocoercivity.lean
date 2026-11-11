-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.WorstCaseBasics
import SilverAudit.SilverConstants
import Mathlib.Analysis.Convex.Deriv

namespace SilverAudit.SilverUpper
open Set
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
set_option maxHeartbeats 3000000

theorem convex_first_order (f : E → ℝ) (g : E → E)
    (hc : ConvexOn ℝ univ f) (hg : ∀ x,HasGradientAt f (g x) x) (x y : E) :
    f x+inner ℝ (g x) (y-x) ≤ f y := by
  let line := fun t : ℝ => x+t • (y-x)
  have hline (t : ℝ) : HasDerivAt line (y-x) t := by
    simpa only [line,id_eq,one_smul] using ((hasDerivAt_id t).smul_const (y-x)).const_add x
  have hconv : ConvexOn ℝ univ (fun t : ℝ => f (line t)) := by
    refine ⟨convex_univ,?_⟩
    intro s hs t ht a b ha hb hab
    have hh := hc.2 (mem_univ (line s)) (mem_univ (line t)) ha hb hab
    have hid : line (a*s+b*t)=a • line s+b • line t := by
      dsimp only [line]
      calc
        _ = (a+b) • x+(a*s+b*t) • (y-x) := by rw [hab,one_smul]
        _ = _ := by module
    simpa only [smul_eq_mul,← hid] using hh
  have hd := (hg (line 0)).hasFDerivAt.comp_hasDerivAt 0 (hline 0)
  have hh := hconv.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1) (by norm_num : (0:ℝ)<1) hd
  simp only [line,zero_smul,add_zero,one_smul,add_sub_cancel,
    InnerProductSpace.toDual_apply_apply,slope_def_field,sub_zero,div_one] at hh
  linarith only [hh]

theorem smooth_upper (f : E → ℝ) (g : E → E)
    (hg : ∀ x,HasGradientAt f (g x) x)
    (hL : ∀ x y,‖g x-g y‖ ≤ ‖x-y‖) (x y : E) :
    f y ≤ f x+inner ℝ (g x) (y-x)+‖y-x‖^2/2 := by
  let v := y-x
  let line := fun t : ℝ => x+t • v
  let F := fun t : ℝ => f (line t)-t*inner ℝ (g x) v-(‖v‖^2/2)*t^2
  have hline (t : ℝ) : HasDerivAt line v t := by
    simpa only [line,id_eq,one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
  have hf (t : ℝ) : HasDerivAt F (inner ℝ (g (line t)) v-inner ℝ (g x) v-‖v‖^2*t) t := by
    have hh := (((hg (line t)).hasFDerivAt.comp_hasDerivAt t (hline t)).sub
      ((hasDerivAt_id t).mul_const (inner ℝ (g x) v))).sub
        (((hasDerivAt_id t).pow 2).const_mul (‖v‖^2/2))
    convert! hh using 1
    simp only [InnerProductSpace.toDual_apply_apply,id_eq,pow_one]
    ring
  have hder (t : ℝ) (ht : t ∈ interior (Icc (0:ℝ) 1)) : deriv F t ≤ 0 := by
    rw [(hf t).deriv]
    have ht0 := (interior_subset ht).1
    have hl := hL (line t) x
    have he : line t-x=t • v := by dsimp only [line]; abel
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht0] at hl
    have hh := real_inner_le_norm (g (line t)-g x) v
    rw [inner_sub_left] at hh
    have hm := mul_le_mul_of_nonneg_right hl (norm_nonneg v)
    nlinarith only [hh,hm]
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc (0:ℝ) 1)
    (continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)).continuousOn
    (fun t _ => (hf t).differentiableAt.differentiableWithinAt) hder
  have hh := hanti (by simp : (0:ℝ) ∈ Icc (0:ℝ) 1)
    (by simp : (1:ℝ) ∈ Icc (0:ℝ) 1) zero_le_one
  dsimp only [F,line,v] at hh
  simp only [one_smul,zero_smul,add_zero,one_pow,zero_pow (by decide : 2 ≠ 0),
    mul_zero,zero_mul,one_mul,sub_zero,add_sub_cancel] at hh
  linarith only [hh]

def cocoercivity (f : E → ℝ) (g : E → E) (x y : E) : ℝ :=
  2*(f x-f y)+2*inner ℝ (g y) (y-x)-‖g y-g x‖^2

theorem cocoercivity_nonnegative (f : E → ℝ) (g : E → E)
    (hc : ConvexOn ℝ univ f) (hg : ∀ x,HasGradientAt f (g x) x)
    (hL : ∀ x y,‖g x-g y‖ ≤ ‖x-y‖) (x y : E) :
    0 ≤ cocoercivity f g x y := by
  let δ := g x-g y
  have hu := smooth_upper f g hg hL x (x-δ)
  have hl := convex_first_order f g hc hg y (x-δ)
  have hvec : x-δ-x=-δ := by abel
  have hvec2 : x-δ-y=(x-y)-δ := by abel
  rw [hvec,norm_neg,inner_neg_right] at hu
  rw [hvec2,inner_sub_right] at hl
  have hid : inner ℝ (g x) δ-inner ℝ (g y) δ=‖δ‖^2 := by
    rw [← inner_sub_left]
    exact real_inner_self_eq_norm_sq δ
  have hn : ‖g y-g x‖=‖δ‖ := by dsimp only [δ]; exact norm_sub_rev _ _
  have hi : inner ℝ (g y) (y-x) = -inner ℝ (g y) (x-y) := by rw [← inner_neg_right]; congr 1; abel
  unfold cocoercivity
  rw [hn,hi]
  nlinarith only [hu,hl,hid]

end
end SilverAudit.SilverUpper
