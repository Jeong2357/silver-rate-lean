-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.SilverUpperBound
import SilverAudit.SharpLowerBound

namespace SilverAudit.Problem
open SilverUpper
noncomputable section
set_option maxHeartbeats 3000000

def optimalWorstCase (n : ℕ) : ENNReal :=
  ⨅ h : {h : List ℝ // h.length=n},worstCase h.val

theorem two_rpow_silverExponent : (2:ℝ)^silverExponent=Silver.rho := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  have hh : Real.log 2*silverExponent=Real.log Silver.rho := by
    change Real.log 2*(Real.log Silver.rho/Real.log 2)=Real.log Silver.rho
    field_simp [Silver.log_two_positive.ne']
  rw [hh,Real.exp_log Silver.rho_positive]

theorem dyadic_rpow_silverExponent (k : ℕ) :
    ((2:ℝ)^k)^silverExponent=Silver.rho^k := by
  rw [← Real.rpow_pow_comm (by norm_num : (0:ℝ) ≤ 2),two_rpow_silverExponent]

/-- An explicit schedule at every horizon: zero padding followed by the largest
dyadic silver prefix that fits. -/
theorem exists_silver_upper (n : ℕ) :
    ∃ h : List ℝ,h.length=n ∧
      worstCase h ≤ ENNReal.ofReal (Silver.rho*((n:ℝ)+1)^(-silverExponent)) := by
  let k := Nat.log2 (n+1)
  have hlow : 2^k ≤ n+1 := Nat.log2_self_le (by omega)
  have hhigh : n+1<2^(k+1) := Nat.lt_log2_self
  have hlen : (schedule k).length ≤ n := by rw [schedule_length]; omega
  let d := n-(schedule k).length
  let h := List.replicate d (0:ℝ)++schedule k
  have hlength : h.length=n := by
    simp only [h,List.length_append,List.length_replicate,d]
    omega
  refine ⟨h,hlength,(silver_worstCase_bound k d).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hn : 0<(n:ℝ)+1 := by positivity
  have hp : 0<silverExponent := Bands.silverExponent_positive
  have hpow : ((n:ℝ)+1)^silverExponent ≤ Silver.rho*Silver.rho^k := by
    have hh : (n:ℝ)+1 ≤ (2:ℝ)^(k+1) := by exact_mod_cast hhigh.le
    have hh' := Real.rpow_le_rpow hn.le hh hp.le
    rw [dyadic_rpow_silverExponent,pow_succ] at hh'
    simpa only [mul_comm] using hh'
  rw [Real.rpow_neg hn.le,← div_eq_mul_inv]
  apply (div_le_div_iff₀ (pow_pos Silver.rho_positive k) (Real.rpow_pos_of_pos hn _)).mpr
  simpa only [one_mul] using hpow

/-- The source optimal-rate corollary, with both constants independent of the
horizon and all signed predetermined schedules. The upper bound is proved from
the locally verified silver energy certificate. -/
theorem optimal_silver_rate : ∃ c C : ℝ,0<c ∧ 0<C ∧ ∀ n : ℕ,
    ENNReal.ofReal (c*((n:ℝ)+1)^(-silverExponent)) ≤ optimalWorstCase n ∧
    optimalWorstCase n ≤ ENNReal.ofReal (C*((n:ℝ)+1)^(-silverExponent)) := by
  obtain ⟨c,hc,hLower⟩ := sharp_lower_bound
  refine ⟨c,Silver.rho,hc,Silver.rho_positive,fun n => ⟨?_,?_⟩⟩
  · apply le_iInf
    intro h
    simpa only [h.property] using hLower h.val
  · obtain ⟨h,hlen,hUpper⟩ := exists_silver_upper n
    exact (iInf_le (fun h : {h : List ℝ // h.length=n} => worstCase h.val) ⟨h,hlen⟩).trans hUpper

end
end SilverAudit.Problem
