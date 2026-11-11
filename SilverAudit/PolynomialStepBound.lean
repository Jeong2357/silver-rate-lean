-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.LargestStep

namespace SilverAudit.Bands
open Capacity
noncomputable section
set_option maxHeartbeats 1600000

/-- The largest-step growth estimate in the ranks lemma, in quantitative
finite form for actual signed schedules and actual worst-case errors. -/
theorem polynomial_step_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ h : Fin n → ℝ,
      2 ≤ (n : ℝ)^Problem.silverExponent →
      Problem.worstCase (List.ofFn h) ≤ ENNReal.ofReal (1/(2*(n : ℝ)^Problem.silverExponent)) →
      ∀ j : Fin n, max (h j) 0 ≤ C*(n : ℝ)^(Problem.silverExponent+2*ε) := by
  let p := Problem.silverExponent
  have hp : 0 < p := silverExponent_positive
  let a := 1/(p+ε)
  have ha : 0 < a := one_div_pos.mpr (by linarith)
  have haν : a < Silver.nu := by
    rw [Silver.nu_is_inverse_exponent]
    simpa only [a,p,one_div] using one_div_lt_one_div_of_lt hp (by linarith : p < p+ε)
  have ha1 : a < 1 := haν.trans Silver.nu_lt_one
  have hap : p*a ≤ 1 := by
    have hh : p/(p+ε) ≤ 1 := (div_le_one (by linarith : 0 < p+ε)).mpr (by linarith)
    simpa only [a,div_eq_mul_inv,one_div,one_mul] using hh
  have hainv : 1/a=p+ε := by dsimp only [a]; field_simp
  obtain ⟨K,hK,hstep⟩ := exists_step_bound a ha haν
  let D := K*(4 : ℝ)^(1/a)
  have hD : 0 < D := mul_pos hK (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨2+D^2,by positivity,fun n hn h hpad herror j => ?_⟩
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hnp : 0 < (n : ℝ)^p := Real.rpow_pos_of_pos hn0 p
  have hs := hstep n h ((n : ℝ)^p) hpad herror j
  have hpad := Real.rpow_add_le_add_rpow (by norm_num : (0 : ℝ) ≤ 1) hnp.le ha.le ha1.le
  rw [Real.one_rpow,← Real.rpow_mul hn0.le] at hpad
  have hnpow : (n : ℝ)^(p*a) ≤ n := by
    have hh := Real.rpow_le_rpow_of_exponent_le hn1 hap
    simpa only [Real.rpow_one] using hh
  have hbase : (n : ℝ)+1+(1+(n : ℝ)^p)^a ≤ 4*n := by linarith
  have hb := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (by positivity : 0 ≤ (n : ℝ)+1+(1+(n : ℝ)^p)^a) hbase (by positivity : 0 ≤ 1/a)) hK.le
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hn0.le] at hb
  have hb0 : 0 ≤ K*((n : ℝ)+1+(1+(n : ℝ)^p)^a)^(1/a) := by positivity
  have hsq : (K*((n : ℝ)+1+(1+(n : ℝ)^p)^a)^(1/a))^2 ≤ (D*(n : ℝ)^(1/a))^2 := by
    dsimp only [D]
    nlinarith
  have hfrac := div_le_div_of_nonneg_right hsq hnp.le
  have hid : (D*(n : ℝ)^(1/a))^2/(n : ℝ)^p=D^2*(n : ℝ)^(p+2*ε) := by
    rw [mul_pow,← Real.rpow_mul_natCast hn0.le,mul_div_assoc,← Real.rpow_sub hn0,hainv]
    congr 2 <;> norm_num <;> ring
  rw [hid] at hfrac
  have hbig : 1 ≤ (n : ℝ)^(p+2*ε) := Real.one_le_rpow hn1 (by linarith)
  change max (h j) 0 ≤ (2+D^2)*(n : ℝ)^(p+2*ε)
  nlinarith

/-- Consequently the actual ranked maximum obeys the claimed eventual growth
bound along every actual endpoint counterexample sequence. -/
theorem counterexample_step_growth (S : CounterexampleSequence) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in Filter.atTop, ∀ j : Fin (S.schedules k).length,
      max ((S.schedules k)[j.val]) 0 ≤ C*((S.schedules k).length : ℝ)^(Problem.silverExponent+2*ε) := by
  obtain ⟨C,hC,hbound⟩ := polynomial_step_bound ε hε
  refine ⟨C,hC,?_⟩
  filter_upwards [S.lengths_escape.eventually_ge_atTop 1,
    (counterPadding_tendsto S).eventually_ge_atTop 2,
    (counterPadding_error_zero S).eventually_lt_const (by norm_num : (0 : ℝ) < 1/2)] with k hn hpad hsmall
  have hp0 : 0 < counterPadding S k := by linarith
  have hr : (Problem.worstCase (S.schedules k)).toReal ≤ 1/(2*counterPadding S k) :=
    (le_div_iff₀ (by linarith : 0 < 2*counterPadding S k)).mpr (by nlinarith)
  have her : Problem.worstCase (S.schedules k) ≤ ENNReal.ofReal (1/(2*counterPadding S k)) := by
    rw [← ENNReal.ofReal_toReal (S.finite_error k)]
    exact ENNReal.ofReal_le_ofReal hr
  have hs : List.ofFn (fun i : Fin (S.schedules k).length => (S.schedules k)[i.val])=S.schedules k :=
    List.ofFn_getElem
  exact hbound (S.schedules k).length hn (fun i => (S.schedules k)[i.val]) hpad (by simpa only [hs,counterPadding] using her)

end
end SilverAudit.Bands
