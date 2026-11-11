-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RankTailBound
import Mathlib.Analysis.MeanInequalities

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 1600000

theorem positive_product_amgm (k : ℕ) (hk : 0 < k) (z : Fin k → ℝ) (hz : ∀ i, 0 ≤ z i) :
    (∏ i : Fin k, z i) ≤ ((∑ i : Fin k, z i)/(k : ℝ))^k := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hgm := Real.geom_mean_le_arith_mean (Finset.univ : Finset (Fin k)) (fun _ => (1 : ℝ)) z
    (fun _ _ => by norm_num) (by simpa using hkR) (fun i _ => hz i)
  simp only [Real.rpow_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,one_mul] at hgm
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg (fun i _ => hz i)) _) hgm k
  rw [Real.rpow_inv_natCast_pow (Finset.prod_nonneg (fun i _ => hz i)) hk.ne'] at hp
  exact hp

/-- The actual product of all nonterminal phi gap costs is controlled by
its actual total mass, with constants independent of the number of cuts. -/
theorem gap_phi_product_bound (k : ℕ) (hk : 0 < k) (m : Fin k → ℝ) (M : ℝ)
    (hm : ∀ i, 0 ≤ m i) (hM : ∑ i : Fin k, m i ≤ M) :
    (∏ i : Fin k, ArcCost.phi (m i)) ≤
      ((ArcCost.phi 0+2)*(1+M/(k : ℝ)))^k := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hM0 : 0 ≤ M := (Finset.sum_nonneg (fun i _ => hm i)).trans hM
  have hz : ∀ i, 0 ≤ ArcCost.phi (m i) := fun i => (ArcCost.phi_positive _ (hm i)).le
  have hp := positive_product_amgm k hk (fun i => ArcCost.phi (m i)) hz
  have hsum := Finset.sum_le_sum (s := Finset.univ) (f := fun i : Fin k => ArcCost.phi (m i))
    (g := fun i : Fin k => ArcCost.phi 0+2*m i) (fun i _ => by
      simpa only [zero_add] using ArcCost.phi_upper_increment 0 (m i) le_rfl (hm i))
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum] at hsum
  have hφ := ArcCost.phi_positive 0 (by norm_num)
  have hmean : (∑ i : Fin k, ArcCost.phi (m i))/(k : ℝ) ≤ (ArcCost.phi 0+2)*(1+M/(k : ℝ)) := by
    apply (div_le_iff₀ hkR).mpr
    have hid : (ArcCost.phi 0+2)*(1+M/(k : ℝ))*(k : ℝ)=(ArcCost.phi 0+2)*((k : ℝ)+M) := by
      field_simp <;> ring
    rw [hid]
    nlinarith [mul_nonneg hφ.le hM0]
  exact hp.trans (pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg (fun i _ => hz i)) hkR.le) hmean k)

end
end SilverAudit.Bands
