-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.GoodDebtBudget

namespace SilverAudit.Bands
open Silver
noncomputable section
set_option maxHeartbeats 2800000

/-- Concavity gives a linear relative debt error, without an asymptotic
derivative estimate, for every nonnegative corrected pivot. -/
theorem power_debt_perturbation (t d : ℝ) (ht : 0<t) (hd : 0 ≤ d) (hdt : d ≤ t) :
    0 ≤ t^nu-(t-d)^nu ∧ t^nu-(t-d)^nu ≤ t^nu*(d/t) := by
  have htp : 0 ≤ t-d := sub_nonneg.mpr hdt
  have hmono := Real.rpow_le_rpow htp (by linarith : t-d ≤ t) nu_positive.le
  have hx0 : 0 ≤ (t-d)/t := div_nonneg htp ht.le
  have hx1 : (t-d)/t ≤ 1 := (div_le_one ht).mpr (by linarith)
  have hself := Real.self_le_rpow_of_le_one hx0 hx1 nu_lt_one.le
  have hscaled := mul_le_mul_of_nonneg_left hself (Real.rpow_nonneg ht.le nu)
  rw [Real.div_rpow htp ht.le] at hscaled
  have hpow : t^nu ≠ 0 := (Real.rpow_pos_of_pos ht nu).ne'
  have heq : t^nu*((t-d)^nu/t^nu)=(t-d)^nu := by field_simp
  rw [heq] at hscaled
  have hr : (t-d)/t+d/t=1 := by field_simp <;> ring
  have hrs : t^nu*((t-d)/t)+t^nu*(d/t)=t^nu := by rw [← mul_add,hr,mul_one]
  exact ⟨sub_nonneg.mpr hmono,by linarith only [hscaled,hrs]⟩

theorem log_debt_ratio (t d : ℝ) (ht : 0<t) (hd : 0 ≤ d) (hdt : d ≤ t/2) :
    |Real.log (1-d/t)| ≤ 2*(d/t) := by
  have hratio0 : 0 ≤ d/t := div_nonneg hd ht.le
  have hratio1 : d/t ≤ 1/2 := (div_le_iff₀ ht).mpr (by linarith)
  have hlog := Calculus.log_ratio_bound (1-d/t) 1 (by norm_num) (by linarith)
  simp only [div_one] at hlog
  calc
    _ ≤ 2*|1-d/t-1| := hlog
    _ = _ := by rw [show 1-d/t-1=-(d/t) by ring,abs_neg,abs_of_nonneg hratio0]

end
end SilverAudit.Bands
