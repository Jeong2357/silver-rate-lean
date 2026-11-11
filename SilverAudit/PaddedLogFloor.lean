-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.PaddedProductBound

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 1800000

theorem cutPhiCost_padded_bound (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (B Λ δ : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hδ : 0 ≤ δ) (hselected : ∀ i, mask i=true → B < h i)
    (hφ : ∀ s : ℝ, 0 ≤ s → ArcCost.phi s ≤ (1+δ)*(s+B)) :
    cutPhiCost n h mask Λ ≤ (1+δ)^((selectedSteps n h mask).length+1)*Real.exp (cutLog n h mask B Λ) := by
  have hmass := paddedGapMasses_nonnegative (cutGapLists n h mask []) 0 Λ le_rfl hΛ
  have hnum := list_phi_product_bound (cutMasses n h mask 0 Λ) B δ (by linarith) hδ hmass hφ
  have hlen : (cutMasses n h mask 0 Λ).length=(selectedSteps n h mask).length+1 :=
    (paddedGapMasses_length _ 0 Λ).trans (cutGapLists_length n h mask [])
  have hmap : (cutMasses n h mask 0 Λ).map (fun x => x+B)=cutMasses n h mask B Λ := paddedGapMasses_add_pad _ B Λ
  rw [hlen,hmap] at hnum
  have hs : ∀ x ∈ selectedSteps n h mask, B < x := by
    intro x hx
    obtain ⟨i,hi,heq⟩ := (selectedSteps_mem_iff n h mask x).mp hx
    rw [← heq]
    exact hselected i hi
  have hdenle := list_pivot_product_mono (selectedSteps n h mask) B hB hs
  have hden : 0 < (cutPivots n h mask B).prod := list_product_positive _ (cutPivots_positive n h mask B hselected)
  have hmasspos : 0 < (cutMasses n h mask B Λ).prod := list_product_positive _ (cutMasses_positive n h mask B Λ (by linarith) hΛ)
  have hN : 0 ≤ ((cutMasses n h mask 0 Λ).map ArcCost.phi).prod := by
    apply List.prod_nonneg
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact (ArcCost.phi_positive y (hmass y hy)).le
  have hfirst := div_le_div_of_nonneg_left hN hden hdenle
  have hsecond := div_le_div_of_nonneg_right hnum hden.le
  have hexp : Real.exp (cutLog n h mask B Λ)=(cutMasses n h mask B Λ).prod/(cutPivots n h mask B).prod := by
    unfold cutLog logCost
    exact Real.exp_log (div_pos hmasspos hden)
  unfold cutPhiCost
  calc
    _ ≤ ((cutMasses n h mask 0 Λ).map ArcCost.phi).prod/(cutPivots n h mask B).prod := hfirst
    _ ≤ ((1+δ)^((selectedSteps n h mask).length+1)*(cutMasses n h mask B Λ).prod)/(cutPivots n h mask B).prod := hsecond
    _ = _ := by rw [hexp]; ring

/-- The actual mixed floor transfers to the actual padded logarithmic cut
cost with the exact number-of-gaps overhead. -/
theorem padded_cut_log_floor (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (B Λ δ : ℝ)
    (hB : 2 ≤ B) (hΛ : 2 ≤ Λ) (hδ : 0 ≤ δ) (hselected : ∀ i, mask i=true → B < h i)
    (hφ : ∀ s : ℝ, 0 ≤ s → ArcCost.phi s ≤ (1+δ)*(s+B))
    (herror : Problem.worstCase (List.ofFn h) ≤ ENNReal.ofReal (1/(2*Λ))) :
    -δ*((selectedSteps n h mask).length+1 : ℕ) ≤ cutLog n h mask B Λ-Real.log Λ := by
  have he : Eligible n h mask := fun i hi => lt_of_le_of_lt hB (hselected i hi)
  have hfloor := small_error_signed_cut_floor n h mask he Λ hΛ herror
  have hbound := cutPhiCost_padded_bound n h mask B Λ δ hB (by linarith) hδ hselected hφ
  have hlog := Real.log_le_log (by linarith : 0 < Λ) (hfloor.trans hbound)
  have hδ1 : 0 < 1+δ := by linarith
  rw [Real.log_mul (pow_ne_zero _ hδ1.ne') (Real.exp_ne_zero _),Real.log_pow,Real.log_exp] at hlog
  have hlogδ := Real.log_le_sub_one_of_pos hδ1
  have hh := mul_le_mul_of_nonneg_left hlogδ (by positivity : (0 : ℝ) ≤ ((selectedSteps n h mask).length+1 : ℕ))
  push_cast at hlog hh ⊢
  nlinarith

end
end SilverAudit.Bands
