-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.MixedScalar

namespace SilverAudit.Glue
open Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 800000

/-- The complete mixed lower bound, in the faithful gap/checkpoint
representation of an arbitrary signed schedule and selected steps exceeding 2. -/
theorem mixed_lower_bound (k : ℕ) (gaps : Fin k → List ℝ) (b : Fin k → ℝ)
    (hb : ∀ i, 2 < b i) (tail : List ℝ) :
    ENNReal.ofReal ((1/(1+2*SignedIntervals.prefixMax tail))*
      (∏ i : Fin k, (b i-1)/ArcCost.phi (SignedIntervals.prefixMax (gaps i)))^2) ≤
      Problem.worstCase (mixedSchedule k gaps b tail) ∧
    ∀ Λ : ℝ, 1 ≤ Λ →
      ENNReal.ofReal ((Λ-1)/(mixedQ k (fun i => SignedIntervals.prefixMax (gaps i)) b Λ
        (SignedIntervals.prefixMax tail))^2) ≤ Problem.worstCase (mixedSchedule k gaps b tail) ∧
      ENNReal.ofReal ((Λ-1)/(mixedQ k (fun i => SignedIntervals.positiveMass (gaps i)) b Λ
        (SignedIntervals.positiveMass tail))^2) ≤ Problem.worstCase (mixedSchedule k gaps b tail) := by
  have hbase := mixed_phi_lower k gaps b (fun i => by linarith [hb i]) tail.length (fun i => tail[i.val])
  simp only [Huber.slope,List.ofFn_getElem,← one_div] at hbase
  refine ⟨hbase,fun Λ hΛ => ?_⟩
  have hs := mixed_scalar_comparison k (fun i => SignedIntervals.prefixMax (gaps i)) b
    (fun i => SignedIntervals.prefixMax_nonneg _) hb Λ (SignedIntervals.prefixMax tail) hΛ
    (SignedIntervals.prefixMax_nonneg _)
  have hfirst := (ENNReal.ofReal_le_ofReal hs).trans hbase
  refine ⟨hfirst,?_⟩
  have hmono := mixed_reciprocal_mono k (fun i => SignedIntervals.prefixMax (gaps i))
    (fun i => SignedIntervals.positiveMass (gaps i)) b (fun i => SignedIntervals.prefixMax_nonneg _)
    (fun i => SignedIntervals.prefixMax_le_positiveMass _) hb Λ
    (SignedIntervals.prefixMax tail) (SignedIntervals.positiveMass tail) hΛ
    (SignedIntervals.prefixMax_nonneg _) (SignedIntervals.prefixMax_le_positiveMass _)
  exact (ENNReal.ofReal_le_ofReal hmono).trans hfirst

end
end SilverAudit.Glue
