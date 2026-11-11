-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.MaximizerNonempty
import SilverAudit.CutPairUpdate

namespace SilverAudit.Capacity
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1600000

/-- Two different coordinates cannot be common to all nonempty active cuts
at a maximizer. The perturbation raises the empty-cut mass and decreases
all the other active cuts' denominator products. -/
theorem maximizer_no_two_common_ordered (n : ℕ) (h : Fin n → ℝ) (Λ : ℝ)
    (hh : ∀ k, 0 ≤ h k) (hΛ : 0 ≤ Λ)
    (hmax : ∀ g : Fin n → ℝ, (∀ k, 0 ≤ g k) → cutValue n g Λ ≤ cutValue n h Λ)
    (i j : Fin n) (hij : i ≠ j) (hi : 2 < h i) (hj : 2 < h j) (horder : h i ≤ h j)
    (hcommon : ∀ mask, Active n h Λ mask → MaskNonempty mask → mask i=true ∧ mask j=true) : False := by
  let u := h i-2
  have hu : 0 < u := sub_pos.mpr hi
  let path : ℝ → Fin n → ℝ := fun t =>
    Function.update (Function.update h i (h i-t)) j (h j+t+t^2/(2*u))
  have hc1 : Continuous (fun t : ℝ => Function.update h i (h i-t)) :=
    continuous_const.update i (continuous_const.sub continuous_id)
  have hc2 : Continuous (fun t : ℝ => h j+t+t^2/(2*u)) := by fun_prop
  have hc : Continuous path := hc1.update j hc2
  have h0 : path 0=h := by simp [path]
  have hfeas : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k, 0 ≤ path t k := by
    filter_upwards [Ioo_mem_nhdsGT hu] with t ht
    have hq : 0 ≤ h i-t := by dsimp [u] at ht; linarith [ht.2]
    have hr : 0 ≤ h j+t+t^2/(2*u) :=
      add_nonneg (add_nonneg (hh j) ht.1.le) (div_nonneg (sq_nonneg t) (by linarith))
    exact nonnegative_update n _ j _ (nonnegative_update n h i _ hh hq) hr
  apply no_increasing_active_path n h Λ hh hΛ hmax path hc.continuousAt h0 hfeas
  intro mask ha
  filter_upwards [Ioo_mem_nhdsGT hu] with t ht
  have hq : 2 < h i-t := by dsimp [u] at ht; linarith [ht.2]
  have hr : 2 < h j+t+t^2/(2*u) := by
    have hn := div_nonneg (sq_nonneg t) (by linarith : 0 ≤ 2*u)
    linarith [ht.1]
  rw [← (active_iff_cost n h Λ mask hh hΛ).mp ha]
  by_cases hN : MaskNonempty mask
  · obtain ⟨hmi,hmj⟩ := hcommon mask ha hN
    apply cutCost_pair_decrease n h mask i j (h i-t) (h j+t+t^2/(2*u)) 0 Λ hij hh le_rfl hΛ ha.1 hmi hmj hq hr
    have hp := ordered_pair_product_decreases u (h j-2) t hu (by dsimp [u]; linarith) ht.1
    dsimp [u] at hp ⊢
    nlinarith
  · have hm := mask_eq_empty_of_not_nonempty mask hN
    subst mask
    have hh1 := nonnegative_update n h i (h i-t) hh (by linarith)
    have hh' := nonnegative_update n (Function.update h i (h i-t)) j
      (h j+t+t^2/(2*u)) hh1 (by linarith)
    apply empty_cost_strict_mass n h (path t) Λ hh hh' hΛ
    dsimp only [path]
    rw [sum_update,sum_update,Function.update_of_ne hij.symm]
    have hpos : 0 < t^2/(2*u) := div_pos (sq_pos_of_pos ht.1) (by linarith)
    linarith

theorem maximizer_no_two_common (n : ℕ) (h : Fin n → ℝ) (Λ : ℝ)
    (hh : ∀ k, 0 ≤ h k) (hΛ : 0 ≤ Λ)
    (hmax : ∀ g : Fin n → ℝ, (∀ k, 0 ≤ g k) → cutValue n g Λ ≤ cutValue n h Λ)
    (i j : Fin n) (hij : i ≠ j) (hi : 2 < h i) (hj : 2 < h j)
    (hcommon : ∀ mask, Active n h Λ mask → MaskNonempty mask → mask i=true ∧ mask j=true) : False := by
  by_cases horder : h i ≤ h j
  · exact maximizer_no_two_common_ordered n h Λ hh hΛ hmax i j hij hi hj horder hcommon
  · exact maximizer_no_two_common_ordered n h Λ hh hΛ hmax j i hij.symm hj hi (le_of_not_ge horder)
      (fun mask ha hn => (hcommon mask ha hn).symm)

end
end SilverAudit.Capacity
