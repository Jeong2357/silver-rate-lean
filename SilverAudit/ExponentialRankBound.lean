-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RankPrefixCost
import SilverAudit.CounterexampleCutGrowth

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 1800000

theorem pow_exp_quadratic_bound (D ε : ℝ) (hD : 0 < D) (hε : 0 < ε) (K : ℕ) :
    D^K/Real.exp (ε*(K : ℝ)*((K : ℝ)+1)/2) ≤ Real.exp ((Real.log D)^2/(2*ε)) := by
  have hlog : (K : ℝ)*Real.log D-ε*(K : ℝ)*((K : ℝ)+1)/2 ≤ (Real.log D)^2/(2*ε) := by
    apply (le_div_iff₀ (by linarith : 0 < 2*ε)).mpr
    have hK : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
    nlinarith [sq_nonneg (ε*(K : ℝ)-Real.log D),mul_nonneg (sq_nonneg ε) hK]
  have heq : D^K/Real.exp (ε*(K : ℝ)*((K : ℝ)+1)/2)=
      Real.exp ((K : ℝ)*Real.log D-ε*(K : ℝ)*((K : ℝ)+1)/2) := by
    rw [Real.exp_sub,Real.exp_nat_mul,Real.exp_log hD]
  rw [heq]
  exact Real.exp_le_exp.mpr hlog

/-- A fixed exponential prefix absorbs every fixed exponential cost per
checkpoint, uniformly in K. Only total residual mass O(lambda) is needed. -/
theorem uniform_prefix_cost (A ε : ℝ) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ) (Λ M : ℝ), 1 ≤ K → 1 ≤ Λ → 0 ≤ M → M ≤ A*Λ →
      ((ArcCost.phi 0+2)*(1+Λ+M))*((ArcCost.phi 0+2)*(1+M/(K : ℝ)))^K /
        ((Λ/2)^K*Real.exp (ε*(K : ℝ)*((K : ℝ)+1)/2)) ≤ C*Λ := by
  let c := ArcCost.phi 0+2
  have hc : 0 < c := by have := ArcCost.phi_positive 0 (by norm_num); dsimp [c]; linarith
  let D := 2*c*(1+A)
  have hD : 0 < D := by dsimp [D]; positivity
  let T := c*(2+A)
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨T*Real.exp ((Real.log D)^2/(2*ε)),mul_pos hT (Real.exp_pos _),fun K Λ M hK hΛ hM hMA => ?_⟩
  have hKR : 1 ≤ (K : ℝ) := by exact_mod_cast hK
  have hK0 : 0 < (K : ℝ) := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hmean : M/(K : ℝ) ≤ M := (div_le_iff₀ hK0).mpr (by nlinarith)
  have htail : c*(1+Λ+M) ≤ T*Λ := by
    dsimp only [T]
    have hh : 1+Λ+M ≤ (2+A)*Λ := by nlinarith
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh hc.le
  have hfactor : c*(1+M/(K : ℝ)) ≤ D*(Λ/2) := by
    have hh : 1+M/(K : ℝ) ≤ (1+A)*Λ := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hh hc.le
    dsimp only [D]
    nlinarith
  have hpower := pow_le_pow_left₀ (mul_nonneg hc.le (by positivity : 0 ≤ 1+M/(K : ℝ))) hfactor K
  have hnum := mul_le_mul htail hpower (pow_nonneg (mul_nonneg hc.le (by positivity : 0 ≤ 1+M/(K : ℝ))) K)
    (mul_nonneg hT.le hΛ0.le)
  have hden : 0 < (Λ/2)^K*Real.exp (ε*(K : ℝ)*((K : ℝ)+1)/2) := by positivity
  have hquot := div_le_div_of_nonneg_right hnum hden.le
  have heq : T*Λ*(D*(Λ/2))^K/((Λ/2)^K*Real.exp (ε*(K : ℝ)*((K : ℝ)+1)/2))=
      T*Λ*(D^K/Real.exp (ε*(K : ℝ)*((K : ℝ)+1)/2)) := by
    rw [mul_pow]
    have hln : (Λ/2)^K ≠ 0 := (pow_pos (by linarith : 0 < Λ/2) K).ne'
    field_simp <;> ring
  rw [heq] at hquot
  have hbound := mul_le_mul_of_nonneg_left (pow_exp_quadratic_bound D ε hD hε K) (mul_nonneg hT.le hΛ0.le)
  change c*(1+Λ+M)*(c*(1+M/(K : ℝ)))^K/
    ((Λ/2)^K*Real.exp (ε*(K : ℝ)*((K : ℝ)+1)/2)) ≤ T*Real.exp ((Real.log D)^2/(2*ε))*Λ
  nlinarith

end
end SilverAudit.Bands
