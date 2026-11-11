-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.MaximizerEmpty
import SilverAudit.CutMassUpdate

namespace SilverAudit.Capacity
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1400000

/-- A nonempty schedule at a global maximum has a nonempty active cut. -/
theorem maximizer_nonempty_active (n : ℕ) (h : Fin (n+1) → ℝ) (Λ : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hΛ : 0 ≤ Λ)
    (hmax : ∀ g : Fin (n+1) → ℝ, (∀ i, 0 ≤ g i) → cutValue (n+1) g Λ ≤ cutValue (n+1) h Λ) :
    ∃ mask, Active (n+1) h Λ mask ∧ MaskNonempty mask := by
  by_contra hn
  have hempty := maximizer_empty_active (n+1) h Λ hh hΛ hmax
  have hall : ∀ mask, Active (n+1) h Λ mask → mask=(fun _ => false) := by
    intro mask ha
    apply mask_eq_empty_of_not_nonempty
    intro hm
    exact hn ⟨mask,ha,hm⟩
  let path : ℝ → Fin (n+1) → ℝ := fun t => Function.update h 0 (h 0+t)
  have hc : Continuous path := continuous_const.update 0 (continuous_const.add continuous_id)
  apply no_increasing_active_path (n+1) h Λ hh hΛ hmax path hc.continuousAt (by simp [path])
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hgt : 0 < t := ht
    exact nonnegative_update (n+1) h 0 (h 0+t) hh (add_nonneg (hh 0) hgt.le)
  · intro mask ha
    have hm := hall mask ha
    subst mask
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hgt : 0 < t := ht
    have hh' := nonnegative_update (n+1) h 0 (h 0+t) hh (by linarith [hh 0])
    rw [← (active_iff_cost (n+1) h Λ (fun _ => false) hh hΛ).mp hempty]
    apply empty_cost_strict_mass (n+1) h (path t) Λ hh hh' hΛ
    dsimp only [path]
    rw [sum_update]
    linarith

end
end SilverAudit.Capacity
