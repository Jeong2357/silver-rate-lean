-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CutUpdate

namespace SilverAudit.Capacity
open Set
noncomputable section
set_option maxHeartbeats 1200000

theorem sum_update (n : ℕ) (h : Fin n → ℝ) (i : Fin n) (q : ℝ) :
    (List.ofFn (Function.update h i q)).sum=(List.ofFn h).sum+q-h i := by
  rw [List.sum_ofFn,List.sum_ofFn]
  have hq := Finset.sum_update_of_mem (Finset.mem_univ i) h q
  have hi := Finset.sum_update_of_mem (Finset.mem_univ i) h (h i)
  simp only [Function.update_eq_self] at hi
  linarith

theorem empty_cost_strict_mass (n : ℕ) (h g : Fin n → ℝ) (Λ : ℝ)
    (hh : ∀ i, 0 ≤ h i) (hg : ∀ i, 0 ≤ g i) (hΛ : 0 ≤ Λ)
    (hmass : (List.ofFn h).sum < (List.ofFn g).sum) :
    cutCost n h (fun _ => false) 0 Λ < cutCost n g (fun _ => false) 0 Λ := by
  have hs : 0 ≤ (List.ofFn h).sum := List.sum_nonneg (by simpa using hh)
  have ht : 0 ≤ (List.ofFn g).sum := List.sum_nonneg (by simpa using hg)
  have hsΛ := add_nonneg hs hΛ
  have htΛ := add_nonneg ht hΛ
  rw [cutCost_empty,cutCost_empty,zero_add,zero_add,
    ArcCost.nonnegativePhi_eq _ hsΛ,ArcCost.nonnegativePhi_eq _ htΛ]
  exact (ENNReal.ofReal_lt_ofReal_iff (ArcCost.phi_positive _ htΛ)).mpr
    (ArcCost.phi_strictMono hsΛ htΛ (by linarith))

end
end SilverAudit.Capacity
