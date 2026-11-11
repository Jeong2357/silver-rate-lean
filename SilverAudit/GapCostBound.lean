-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RankCutMass

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 1600000

/-- The real mixed cost is controlled by the actual aggregate unselected
mass. The nonterminal product uses AM-GM; the terminal padding occurs once. -/
theorem mixed_cost_gap_bound (k : ℕ) (hk : 0 < k) (m b : Fin k → ℝ) (Λ s M : ℝ)
    (hm : ∀ i, 0 ≤ m i) (hb : ∀ i, 2 < b i) (hΛ : 0 ≤ Λ) (hs : 0 ≤ s)
    (hM : (∑ i : Fin k, m i)+s ≤ M) :
    Glue.mixedQ k m b Λ s ≤
      ((ArcCost.phi 0+2)*(1+Λ+M))*((ArcCost.phi 0+2)*(1+M/(k : ℝ)))^k /
        (∏ i : Fin k, (b i-2)) := by
  have hφ := ArcCost.phi_positive 0 (by norm_num)
  have hsum : 0 ≤ ∑ i : Fin k, m i := Finset.sum_nonneg (fun i _ => hm i)
  have hM0 : 0 ≤ M := by linarith
  have hms : (∑ i : Fin k, m i) ≤ M := by linarith
  have hprod := gap_phi_product_bound k hk m M hm hms
  have hφtail : ArcCost.phi (Λ+s) ≤ (ArcCost.phi 0+2)*(1+Λ+M) := by
    have hupper := ArcCost.phi_upper_increment 0 (Λ+s) le_rfl (add_nonneg hΛ hs)
    rw [zero_add] at hupper
    have hnonneg := mul_nonneg hφ.le (add_nonneg hΛ hM0)
    nlinarith
  have hnum := mul_le_mul hφtail hprod (Finset.prod_nonneg (fun i _ => (ArcCost.phi_positive _ (hm i)).le))
    (by positivity : 0 ≤ (ArcCost.phi 0+2)*(1+Λ+M))
  have hden : 0 ≤ ∏ i : Fin k, (b i-2) := by
    apply Finset.prod_nonneg
    intro i _
    linarith [hb i]
  have hQ : Glue.mixedQ k m b Λ s=
      (ArcCost.phi (Λ+s)*(∏ i : Fin k, ArcCost.phi (m i)))/(∏ i : Fin k, (b i-2)) := by
    unfold Glue.mixedQ
    rw [Finset.prod_div_distrib]
    ring
  rw [hQ]
  exact div_le_div_of_nonneg_right hnum hden

end
end SilverAudit.Bands
