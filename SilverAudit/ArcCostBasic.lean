-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ArcLocalLemma

namespace SilverAudit.ArcCost
open Set
open SilverAudit.Arc
noncomputable section
set_option maxHeartbeats 800000

abbrev Curvature := {k : ℝ // 0 < k ∧ k ≤ 1/16}
instance : Nonempty Curvature := ⟨⟨1/16,by norm_num,le_rfl⟩⟩
def c (k : Curvature) : ℝ := constantRadius k.val (2*k.val) 0
def H (k : Curvature) : ℝ := c k+c k*(1+k.val⁻¹)*terminalAngle (2*k.val)*
  Real.exp (terminalAngle (2*k.val)/k.val)
def padding (k : Curvature) : ℝ :=
  max 2 (2/c k*(2*k.val+(H k+1)/(2*k.val)))
def affineCost (k : Curvature) (s : ℝ) : ℝ := c k*(s+padding k)
def phi (s : ℝ) : ℝ := ⨅ k : Curvature, affineCost k s

theorem c_positive (k : Curvature) : 0 < c k := constantRadius_positive _ _ _
theorem c_ge_one (k : Curvature) : 1 ≤ c k := by
  have hk := k.property.1
  exact geometry_radius_ge_one (2*k.val) (by positivity) _ (constant_geometry k.val k.property.1 k.property.2)
theorem H_positive (k : Curvature) : 0 < H k := by
  have hc := c_positive k
  have hk := k.property.1
  have ht := (terminalAngle_bounds (2*k.val) (by positivity)).1
  unfold H
  positivity
theorem padding_ge_two (k : Curvature) : 2 ≤ padding k := le_max_left _ _

theorem affineCost_lower (k : Curvature) (s : ℝ) (hs : 0 ≤ s) : s+2 ≤ affineCost k s := by
  have hc := c_ge_one k
  have ha := padding_ge_two k
  have hm := mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ s+padding k by linarith)
  unfold affineCost
  nlinarith

theorem affineCost_bddBelow (s : ℝ) (hs : 0 ≤ s) : BddBelow (range (fun k : Curvature => affineCost k s)) := by
  refine ⟨s+2,?_⟩
  rintro a ⟨k,rfl⟩
  exact affineCost_lower k s hs

theorem phi_le (s : ℝ) (hs : 0 ≤ s) (k : Curvature) : phi s ≤ affineCost k s :=
  ciInf_le (affineCost_bddBelow s hs) k

theorem phi_lower (s : ℝ) (hs : 0 ≤ s) : s+2 ≤ phi s :=
  le_ciInf (fun k => affineCost_lower k s hs)

theorem phi_increment (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : phi s+t ≤ phi (s+t) := by
  apply le_ciInf
  intro k
  have hl := phi_le s hs k
  have hm := mul_le_mul_of_nonneg_right (c_ge_one k) ht
  unfold affineCost at *
  nlinarith

theorem phi_strictMono : StrictMonoOn phi (Ici (0 : ℝ)) := by
  intro s hs t ht hst
  have h := phi_increment s (t-s) hs (sub_nonneg.mpr hst.le)
  rw [add_sub_cancel] at h
  linarith

theorem phi_concave : ConcaveOn ℝ (Ici 0) phi := by
  refine ⟨convex_Ici 0,fun s hs t ht a b ha hb hab => ?_⟩
  change a*phi s+b*phi t ≤ phi (a*s+b*t)
  apply le_ciInf
  intro k
  have h1 := mul_le_mul_of_nonneg_left (phi_le s hs k) ha
  have h2 := mul_le_mul_of_nonneg_left (phi_le t ht k) hb
  have he : affineCost k (a*s+b*t)=a*affineCost k s+b*affineCost k t := by
    unfold affineCost
    linear_combination -(c k*padding k)*hab
  rw [he]
  linarith

theorem phi_approximate (s η : ℝ) (hs : 0 ≤ s) (hη : 0 < η) :
    ∃ k : Curvature, phi s ≤ affineCost k s ∧ affineCost k s < phi s+η := by
  obtain ⟨k,hk⟩ := exists_lt_of_ciInf_lt (show (⨅ k : Curvature, affineCost k s) < phi s+η by change phi s < phi s+η; linarith)
  exact ⟨k,phi_le s hs k,hk⟩

theorem phi_linear_upper : ∃ C > 0, ∀ s : ℝ, 0 ≤ s → phi s ≤ C*(1+s) := by
  let k : Curvature := ⟨1/16,by norm_num,le_rfl⟩
  let C := c k*(padding k+1)
  have hc := c_positive k
  have ha := padding_ge_two k
  have hC : 0 < C := mul_pos hc (by linarith)
  refine ⟨C,hC,fun s hs => ?_⟩
  have h := phi_le s hs k
  have hp := mul_nonneg (show 0 ≤ padding k from by linarith) hs
  unfold affineCost at h
  have hh := mul_nonneg hc.le hp
  dsimp [C]
  nlinarith

end
end SilverAudit.ArcCost
