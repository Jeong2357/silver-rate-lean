-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ActiveIntersection
import SilverAudit.CapacityMaximum

namespace SilverAudit.Capacity
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1400000

theorem active_iff_cost (n : ℕ) (h : Fin n → ℝ) (Λ : ℝ) (mask : Fin n → Bool)
    (hh : ∀ i, 0 ≤ h i) (hΛ : 0 ≤ Λ) :
    Active n h Λ mask ↔ cutCost n h mask 0 Λ=cutValue n h Λ := by
  constructor
  · intro hA
    rw [cutCost_eq_ofReal n h mask 0 Λ hh le_rfl hΛ hA.1,hA.2]
    exact ENNReal.ofReal_toReal (cutValue_ne_top n h Λ)
  · intro heq
    have he : Eligible n h mask := (cutCost_finite_iff n h mask 0 Λ).mp
      (heq ▸ cutValue_ne_top n h Λ)
    refine ⟨he,?_⟩
    rw [cutCost_eq_ofReal n h mask 0 Λ hh le_rfl hΛ he] at heq
    have heqr := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_ofReal (realCutCost_positive n h mask 0 Λ hh le_rfl hΛ he).le] at heqr
    exact heqr

/-- For a finite family of continuous costs, a feasible path that strictly
raises every active cost contradicts global maximality of their minimum. -/
theorem no_increasing_active_path (n : ℕ) (h : Fin n → ℝ) (Λ : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hΛ : 0 ≤ Λ)
    (hmax : ∀ g : Fin n → ℝ, (∀ i, 0 ≤ g i) → cutValue n g Λ ≤ cutValue n h Λ)
    (path : ℝ → Fin n → ℝ) (hc : ContinuousAt path 0) (h0 : path 0=h)
    (hfeas : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, 0 ≤ path t i)
    (hrise : ∀ mask, Active n h Λ mask →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), cutValue n h Λ < cutCost n (path t) mask 0 Λ) : False := by
  have hall : ∀ mask : Fin n → Bool,
      ∀ᶠ t in 𝓝[>] (0 : ℝ), cutValue n h Λ < cutCost n (path t) mask 0 Λ := by
    intro mask
    by_cases ha : Active n h Λ mask
    · exact hrise mask ha
    · have hlt : cutValue n h Λ < cutCost n h mask 0 Λ :=
        lt_of_le_of_ne (cutValue_le_cut n h Λ mask)
          (fun heq => ha ((active_iff_cost n h Λ mask hh hΛ).mpr heq.symm))
      have hcomp : ContinuousAt (fun t => cutCost n (path t) mask 0 Λ) 0 :=
        (cutCost_continuous n mask Λ).continuousAt.comp
          (f := fun t : ℝ => (path t, (0 : ℝ))) (x := (0 : ℝ))
          (hc.prodMk continuousAt_const)
      have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), cutValue n h Λ < cutCost n (path t) mask 0 Λ :=
        hcomp (Ioi_mem_nhds (by simpa [h0] using hlt))
      exact hmem.filter_mono nhdsWithin_le_nhds
  have hevent := (Filter.eventually_all.mpr hall).and hfeas
  obtain ⟨t,ht,hft⟩ := hevent.exists
  have hlt : cutValue n h Λ < cutValue n (path t) Λ :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun mask _ => ht mask)
  exact (not_lt_of_ge (hmax (path t) hft)) hlt

end
end SilverAudit.Capacity
