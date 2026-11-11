-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CutUpdate

namespace SilverAudit.Capacity
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1400000

theorem mask_eq_empty_of_not_nonempty {n : ℕ} (mask : Fin n → Bool) (hn : ¬MaskNonempty mask) :
    mask=(fun _ => false) := by
  funext i
  cases hm : mask i with
  | false => rfl
  | true => exact False.elim (hn ⟨i,hm⟩)

/-- A maximizing schedule cannot have a coordinate selected by every active cut. -/
theorem maximizer_no_common_index (n : ℕ) (h : Fin n → ℝ) (Λ : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hΛ : 0 ≤ Λ)
    (hmax : ∀ g : Fin n → ℝ, (∀ i, 0 ≤ g i) → cutValue n g Λ ≤ cutValue n h Λ)
    (i : Fin n) (hcommon : ∀ mask, Active n h Λ mask → mask i=true) : False := by
  obtain ⟨mask,ha⟩ := active_exists n h Λ hh hΛ
  have hi : 2 < h i := ha.1 i (hcommon mask ha)
  let path : ℝ → Fin n → ℝ := fun t => Function.update h i (h i-t)
  have hc : Continuous path := continuous_const.update i (continuous_const.sub continuous_id)
  have h0 : path 0=h := by simp [path]
  apply no_increasing_active_path n h Λ hh hΛ hmax path hc.continuousAt h0
  · filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < h i-2)] with t ht
    exact nonnegative_update n h i (h i-t) hh (by linarith [ht.2])
  · intro s hs
    filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < h i-2)] with t ht
    rw [← (active_iff_cost n h Λ s hh hΛ).mp hs]
    exact cutCost_decrease_selected n h s i 0 Λ t hh le_rfl hΛ hs.1 (hcommon s hs) ht.1 ht.2

/-- The empty cut is active at every global maximizer of the actual minimum. -/
theorem maximizer_empty_active (n : ℕ) (h : Fin n → ℝ) (Λ : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hΛ : 0 ≤ Λ)
    (hmax : ∀ g : Fin n → ℝ, (∀ i, 0 ≤ g i) → cutValue n g Λ ≤ cutValue n h Λ) :
    Active n h Λ (fun _ => false) := by
  classical
  by_contra hne
  let F : Finset (Fin n → Bool) := Finset.univ.filter (Active n h Λ)
  have hA : ∀ s ∈ F, Active n h Λ s := by simpa [F]
  obtain ⟨s,hs⟩ := active_exists n h Λ hh hΛ
  have hF : F.Nonempty := ⟨s,by simp [F,hs]⟩
  have hN : ∀ s ∈ F, MaskNonempty s := by
    intro s hs
    by_contra hn
    have he := mask_eq_empty_of_not_nonempty s hn
    exact hne (he ▸ hA s hs)
  obtain ⟨i,hi⟩ := active_common_index n h Λ hh hΛ F hF hA hN
  exact maximizer_no_common_index n h Λ hh hΛ hmax i (fun mask ha => hi mask (by simp [F,ha]))

end
end SilverAudit.Capacity
