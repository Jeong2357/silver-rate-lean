-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.RankPotentialBound

namespace SilverAudit.Bands
noncomputable section
set_option maxHeartbeats 1800000

/-- The capped weak rank envelope has summable mass of size W*a^(1-nu).
The proof splits at the actual integer ceiling of W/a^nu. -/
theorem capped_rank_series (n : ℕ) (f : ℕ → ℝ) (a W : ℝ) (ha : 0 < a)
    (haW : a^Silver.nu ≤ W) (hcap : ∀ j < n, f j ≤ a)
    (henv : ∀ j < n, f j ≤ W^Problem.silverExponent*((j : ℝ)+1)^(-Problem.silverExponent)) :
    (∑ j ∈ Finset.range n,f j) ≤
      (2+Problem.silverExponent/(Problem.silverExponent-1))*W*a^(1-Silver.nu) := by
  let p := Problem.silverExponent
  let c := W/a^Silver.nu
  have hpow : 0 < a^Silver.nu := Real.rpow_pos_of_pos ha _
  have hW : 0 < W := hpow.trans_le haW
  have hc1 : 1 ≤ c := (le_div_iff₀ hpow).mpr (by simpa using haW)
  have hc : 0 < c := by linarith
  let N := Nat.ceil c
  have hNc : c ≤ (N : ℝ) := Nat.le_ceil c
  have hNupper : (N : ℝ) ≤ 2*c := by have hh := Nat.ceil_lt_add_one hc.le; dsimp [N]; linarith
  have hN0 : 0 < (N : ℝ) := hc.trans_le hNc
  have hp0 : 0 < p := silverExponent_positive
  have hp1 : 1 < p := silverExponent_gt_one
  let q := p/(p-1)
  have hq : 0 ≤ q := div_nonneg hp0.le (by linarith)
  have hca : c*a=W*a^(1-Silver.nu) := by
    dsimp only [c]
    rw [Real.rpow_sub ha,Real.rpow_one]
    ring
  have hcp : W^p*c^(1-p)=W*a^(1-Silver.nu) := by
    have hnp := nu_mul_exponent
    rw [Real.rpow_sub hc,Real.rpow_one]
    have hcPow : c^p=W^p/a := by
      dsimp only [c]
      rw [Real.div_rpow hW.le hpow.le,← Real.rpow_mul ha.le]
      change W^p/a^(Silver.nu*p)=W^p/a
      rw [hnp,Real.rpow_one]
    rw [hcPow]
    have hwPow : W^p ≠ 0 := (Real.rpow_pos_of_pos hW _).ne'
    rw [← hca]
    field_simp <;> ring
  have hprefix (m : ℕ) (hm : m ≤ n) : (∑ j ∈ Finset.range m,f j) ≤ (m : ℝ)*a := by
    have hh := Finset.sum_le_sum (s := Finset.range m) (f := f) (g := fun _ => a)
      (fun j hj => hcap j ((Finset.mem_range.mp hj).trans_le hm))
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using hh
  by_cases hNn : N ≤ n
  · have hpre := hprefix N hNn
    have htail : (∑ j ∈ Finset.Ico N n,f j) ≤ W^p*(∑ j ∈ Finset.Ico N n,((j : ℝ)+1)^(-p)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      exact henv j (Finset.mem_Ico.mp hj).2
    have hseries := rank_tail_series p hp1 N n
    have hpowdec : ((N : ℝ)+1)^(1-p) ≤ c^(1-p) :=
      Real.rpow_le_rpow_of_nonpos hc (by linarith) (by linarith)
    have hseries' := mul_le_mul_of_nonneg_left hpowdec hq
    have htailBound : (∑ j ∈ Finset.Ico N n,f j) ≤ W^p*q*c^(1-p) := by
      have hh := mul_le_mul_of_nonneg_left (hseries.trans hseries') (Real.rpow_nonneg hW.le p)
      dsimp only [q] at hh ⊢
      nlinarith
    have hpreBound : (∑ j ∈ Finset.range N,f j) ≤ 2*c*a := by nlinarith [mul_le_mul_of_nonneg_right hNupper ha.le]
    have hsum := Finset.sum_range_add_sum_Ico f hNn
    dsimp only [q] at htailBound
    rw [show W^p*(p/(p-1))*c^(1-p)=(p/(p-1))*(W^p*c^(1-p)) by ring,hcp] at htailBound
    rw [mul_assoc 2 c a,hca] at hpreBound
    dsimp only [p] at htailBound hpreBound
    nlinarith
  · have hnm : (n : ℝ) ≤ N := by exact_mod_cast (le_of_not_ge hNn)
    have hh := hprefix n le_rfl
    have hna := mul_le_mul_of_nonneg_right (hnm.trans hNupper) ha.le
    have hextra := mul_nonneg hq (mul_nonneg hW.le (Real.rpow_nonneg ha.le (1-Silver.nu)))
    rw [mul_assoc 2 c a,hca] at hna
    dsimp only [q,p] at hextra
    nlinarith

end
end SilverAudit.Bands
