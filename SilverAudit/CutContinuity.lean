-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CutCost
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Lattice

namespace SilverAudit.Capacity
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000

/-- Every fixed cut has a genuinely continuous extended cost, including at
step=2. On the original nonnegative domain this is exactly its gap product. -/
theorem cutCost_continuous (n : ℕ) (mask : Fin n → Bool) (Λ : ℝ) :
    Continuous (fun x : (Fin n → ℝ) × ℝ => cutCost n x.1 mask x.2 Λ) := by
  induction n with
  | zero =>
    exact ENNReal.continuous_ofReal.comp
      (ArcCost.nonnegativePhi_continuous.comp (continuous_snd.add_const Λ))
  | succ n ih =>
    by_cases hm : mask 0=true
    · have hnum : Continuous (fun x : (Fin (n+1) → ℝ) × ℝ => ENNReal.ofReal (ArcCost.nonnegativePhi x.2)) :=
        ENNReal.continuous_ofReal.comp (ArcCost.nonnegativePhi_continuous.comp continuous_snd)
      have hden : Continuous (fun x : (Fin (n+1) → ℝ) × ℝ => ENNReal.ofReal (max (x.1 0-2) 0)) := by
        have hc : Continuous (fun x : (Fin (n+1) → ℝ) × ℝ => max (x.1 0-2) 0) := by fun_prop
        exact ENNReal.continuous_ofReal.comp hc
      have hdiv : Continuous (fun x : (Fin (n+1) → ℝ) × ℝ =>
          ENNReal.ofReal (ArcCost.nonnegativePhi x.2)/ENNReal.ofReal (max (x.1 0-2) 0)) := by
        apply continuous_iff_continuousAt.mpr
        intro x
        exact ENNReal.Tendsto.div hnum.continuousAt
          (Or.inl (ENNReal.ofReal_pos.mpr (ArcCost.nonnegativePhi_positive x.2)).ne')
          hden.continuousAt (Or.inl ENNReal.ofReal_ne_top)
      have hmap : Continuous (fun x : (Fin (n+1) → ℝ) × ℝ => ((fun i : Fin n => x.1 i.succ),(0 : ℝ))) := by fun_prop
      have hrec := (ih (fun i => mask i.succ)).comp hmap
      have hprod := hdiv.ennreal_mul hrec
        (fun x => Or.inl (ENNReal.div_pos
          (ENNReal.ofReal_pos.mpr (ArcCost.nonnegativePhi_positive x.2)).ne' ENNReal.ofReal_ne_top).ne')
        (fun x => Or.inl (cutCost_positive n (fun i => x.1 i.succ) (fun i => mask i.succ) 0 Λ).ne')
      simpa [cutCost,hm,Function.comp_def] using hprod
    · have hmap : Continuous (fun x : (Fin (n+1) → ℝ) × ℝ =>
          ((fun i : Fin n => x.1 i.succ),x.2+x.1 0)) := by fun_prop
      have hrec := (ih (fun i => mask i.succ)).comp hmap
      simpa [cutCost,hm,Function.comp_def] using hrec

theorem cutValue_continuous (n : ℕ) (Λ : ℝ) : Continuous (fun h : Fin n → ℝ => cutValue n h Λ) := by
  apply Continuous.finset_inf'_apply
  intro mask hm
  exact (cutCost_continuous n mask Λ).comp (continuous_id.prodMk continuous_const)

theorem cutValue_real_continuous (n : ℕ) (Λ : ℝ) : Continuous (fun h : Fin n → ℝ => (cutValue n h Λ).toReal) := by
  apply continuous_iff_continuousAt.mpr
  intro h
  exact (ENNReal.continuousAt_toReal (cutValue_ne_top n h Λ)).comp
    (f := fun h : Fin n → ℝ => cutValue n h Λ) (x := h) (cutValue_continuous n Λ).continuousAt

/-- The finite minimum is achieved, and an achieving cut has finite positive
cost rather than an invalid selected step of size at most 2. -/
theorem cutValue_attained (n : ℕ) (h : Fin n → ℝ) (Λ : ℝ) :
    ∃ mask : Fin n → Bool, cutCost n h mask 0 Λ=cutValue n h Λ ∧ cutCost n h mask 0 Λ ≠ ⊤ := by
  obtain ⟨mask,hm,he⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty :
    (Finset.univ : Finset (Fin n → Bool)).Nonempty) (fun mask => cutCost n h mask 0 Λ)
  exact ⟨mask,he.symm,he.symm ▸ cutValue_ne_top n h Λ⟩

end
end SilverAudit.Capacity
