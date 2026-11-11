-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.PhiRegularity
import SilverAudit.ArcCostAsymptotic
import Mathlib.Topology.Order.IntermediateValue

namespace SilverAudit.ArcCost
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem phi_ratio_tendsto : Tendsto (fun s : ℝ => phi s/s) atTop (𝓝 1) := by
  obtain ⟨C,hC,s₀,hs₀,hupper⟩ := phi_asymptotic_upper
  have hinvLog : Tendsto (fun s : ℝ => (Real.log s)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hu : Tendsto (fun s : ℝ => 1+C/Real.log s) atTop (𝓝 1) := by
    simpa only [div_eq_mul_inv,mul_zero,add_zero] using
      (tendsto_const_nhds (x := 1)).add ((tendsto_const_nhds (x := C)).mul hinvLog)
  have hlo : ∀ᶠ s : ℝ in atTop, 1 ≤ phi s/s := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    apply (le_div_iff₀ hs).mpr
    have h := phi_lower s hs.le
    linarith
  have hhi : ∀ᶠ s : ℝ in atTop, phi s/s ≤ 1+C/Real.log s := by
    filter_upwards [eventually_ge_atTop s₀] with s hs
    apply (div_le_iff₀ (hs₀.trans_le hs)).mpr
    have h := hupper s hs
    nlinarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu hlo hhi

def phiMap : Ici (0 : ℝ) → Ici (phi 0) := fun s =>
  ⟨phi s,phi_strictMono.monotoneOn (by change (0 : ℝ) ≤ 0; rfl) s.property s.property⟩

theorem phiMap_bijective : Function.Bijective phiMap := by
  constructor
  · intro x y he
    apply Subtype.ext
    exact phi_strictMono.injOn x.property y.property (congrArg Subtype.val he)
  · intro y
    let B := max 0 y.val
    have hB : 0 ≤ B := le_max_left _ _
    have hφB : y.val ≤ phi B := by
      have h := phi_lower B hB
      have hy : y.val ≤ B := le_max_right _ _
      linarith
    have hcont : ContinuousOn phi (Icc 0 B) := phi_continuousOn.mono (fun x hx => hx.1)
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc hB hcont ⟨y.property,hφB⟩
    exact ⟨⟨x,hx.1⟩,Subtype.ext he⟩

def phiOrderIso : Ici (0 : ℝ) ≃o Ici (phi 0) where
  toEquiv := Equiv.ofBijective phiMap phiMap_bijective
  map_rel_iff' := by
    intro x y
    change phi x.val ≤ phi y.val ↔ x.val ≤ y.val
    constructor
    · intro h
      by_contra hn
      have hlt : y.val < x.val := lt_of_not_ge hn
      have hφ := phi_strictMono y.property x.property hlt
      linarith
    · intro h
      exact phi_strictMono.monotoneOn x.property y.property h

def inversePhi (s : ℝ) : ℝ := if hs : phi 0 ≤ s then (phiOrderIso.symm ⟨s,hs⟩).val else 0

theorem inversePhi_nonnegative (s : ℝ) : 0 ≤ inversePhi s := by
  unfold inversePhi
  split_ifs with hs
  · exact (phiOrderIso.symm ⟨s,hs⟩).property
  · rfl

theorem phi_inversePhi (s : ℝ) (hs : phi 0 ≤ s) : phi (inversePhi s)=s := by
  have h := congrArg Subtype.val (phiOrderIso.apply_symm_apply ⟨s,hs⟩)
  change phi ((phiOrderIso.symm ⟨s,hs⟩).val)=s at h
  simpa only [inversePhi,dif_pos hs] using h

theorem inversePhi_phi (s : ℝ) (hs : 0 ≤ s) : inversePhi (phi s)=s := by
  have hbound : phi 0 ≤ phi s := phi_strictMono.monotoneOn (by change (0 : ℝ) ≤ 0; rfl) hs hs
  have h := congrArg Subtype.val (phiOrderIso.symm_apply_apply ⟨s,hs⟩)
  change (phiOrderIso.symm ⟨phi s,hbound⟩).val=s at h
  simpa only [inversePhi,dif_pos hbound] using h

theorem inversePhi_mono (s t : ℝ) (hs : phi 0 ≤ s) (hst : s ≤ t) : inversePhi s ≤ inversePhi t := by
  have ht := hs.trans hst
  have h := phiOrderIso.symm.monotone (show (⟨s,hs⟩ : Ici (phi 0)) ≤ ⟨t,ht⟩ from hst)
  change (phiOrderIso.symm ⟨s,hs⟩).val ≤ (phiOrderIso.symm ⟨t,ht⟩).val at h
  simpa only [inversePhi,dif_pos hs,dif_pos ht] using h

/-- The actual inverse is convex on its stated domain, as required by the
capacity recurrence proof. -/
theorem inversePhi_convex : ConvexOn ℝ (Ici (phi 0)) inversePhi := by
  refine ⟨convex_Ici _,fun x hx y hy a b ha hb hab => ?_⟩
  have hs : phi 0 ≤ a*x+b*y := by
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hx),mul_nonneg hb (sub_nonneg.mpr hy),
      congrArg (fun t : ℝ => t*phi 0) hab]
  have hpoint : 0 ≤ a*inversePhi x+b*inversePhi y :=
    add_nonneg (mul_nonneg ha (inversePhi_nonnegative x)) (mul_nonneg hb (inversePhi_nonnegative y))
  have hc := phi_concave.2 (inversePhi_nonnegative x) (inversePhi_nonnegative y) ha hb hab
  rw [phi_inversePhi x hx,phi_inversePhi y hy] at hc
  have hinv := inversePhi_mono (a*x+b*y) (phi (a*inversePhi x+b*inversePhi y)) hs hc
  rw [inversePhi_phi _ hpoint] at hinv
  exact hinv

end
end SilverAudit.ArcCost
