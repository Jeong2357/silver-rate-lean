-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ArcCostEstimates
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Slope

namespace SilverAudit.ArcCost
open Set
noncomputable section
set_option maxHeartbeats 1000000

theorem phi_positive (s : ℝ) (hs : 0 ≤ s) : 0 < phi s := by have h := phi_lower s hs; linarith

/-- The explicit infimum has all secant slopes between 1 and 2. -/
theorem phi_upper_increment (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : phi (s+t) ≤ phi s+2*t := by
  have h : phi (s+t)-2*t ≤ phi s := by
    apply le_ciInf
    intro k
    have hlo := phi_le (s+t) (add_nonneg hs ht) k
    have hct := mul_le_mul_of_nonneg_right (c_le_two k) ht
    unfold affineCost at *
    nlinarith
  linarith

theorem phi_absolute_bound (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : |phi s-phi t| ≤ 2*|s-t| := by
  have hordered (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) : |phi s-phi t| ≤ 2*|s-t| := by
    have hlo := phi_increment s (t-s) hs (sub_nonneg.mpr hst)
    have hhi := phi_upper_increment s (t-s) hs (sub_nonneg.mpr hst)
    rw [add_sub_cancel] at hlo hhi
    rw [abs_of_nonpos (by linarith : phi s-phi t ≤ 0),abs_of_nonpos (by linarith : s-t ≤ 0)]
    linarith
  rcases le_total s t with hst | hts
  · exact hordered s t hs hst
  · have h := hordered t s ht hts
    simpa only [abs_sub_comm] using h

theorem phi_lipschitzOn : LipschitzOnWith 2 phi (Ici 0) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  simpa only [Real.dist_eq,NNReal.coe_ofNat] using phi_absolute_bound s t hs ht

theorem phi_continuousOn : ContinuousOn phi (Ici 0) := phi_lipschitzOn.continuousOn

def logPhi (s : ℝ) : ℝ := Real.log (phi s)

/-- Strict log-concavity of the actual infimum cost, including its endpoint 0. -/
theorem logPhi_strictConcave : StrictConcaveOn ℝ (Ici 0) logPhi := by
  refine ⟨convex_Ici 0,fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hφxy : phi x ≠ phi y := by intro he; exact hxy (phi_strictMono.injOn hx hy he)
  have hstrict := strictConcaveOn_log_Ioi.2 (phi_positive x hx) (phi_positive y hy) hφxy ha hb hab
  have hconc := phi_concave.2 hx hy ha.le hb.le hab
  have hpos : 0 < a*phi x+b*phi y := add_pos (mul_pos ha (phi_positive x hx)) (mul_pos hb (phi_positive y hy))
  have hmono := Real.log_le_log hpos hconc
  exact hstrict.trans_le hmono

/-- Strictly decreasing increments of log(phi), with no differentiability
assumption on the concave infimum defining phi. -/
theorem logPhi_decreasing_increment (x y δ : ℝ) (hx : 0 ≤ x) (hxy : x < y) (hδ : 0 < δ) :
    logPhi (y+δ)-logPhi y < logPhi (x+δ)-logPhi x := by
  let a := δ/(y-x+δ)
  let b := (y-x)/(y-x+δ)
  have hden : 0 < y-x+δ := by linarith
  have ha : 0 < a := div_pos hδ hden
  have hb : 0 < b := div_pos (sub_pos.mpr hxy) hden
  have hab : a+b=1 := by dsimp [a,b]; field_simp <;> ring
  have hne : x ≠ y+δ := by linarith
  have h1 := logPhi_strictConcave.2 hx (show 0 ≤ y+δ by linarith) hne hb ha (by linarith : b+a=1)
  have h2 := logPhi_strictConcave.2 hx (show 0 ≤ y+δ by linarith) hne ha hb hab
  have he1 : b*x+a*(y+δ)=x+δ := by dsimp [a,b]; field_simp <;> ring
  have he2 : a*x+b*(y+δ)=y := by dsimp [a,b]; field_simp <;> ring
  change b*logPhi x+a*logPhi (y+δ) < logPhi (b*x+a*(y+δ)) at h1
  change a*logPhi x+b*logPhi (y+δ) < logPhi (a*x+b*(y+δ)) at h2
  rw [he1] at h1
  rw [he2] at h2
  nlinarith [congrArg (fun t : ℝ => t*logPhi x) hab,congrArg (fun t : ℝ => t*logPhi (y+δ)) hab]

end
end SilverAudit.ArcCost
