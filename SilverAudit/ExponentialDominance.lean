-- SPDX-License-Identifier: GPL-3.0-only
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace SilverAudit.ExponentialDominance
open Filter
open scoped Topology
noncomputable section

theorem power_exp_le_eventually (C r a b : ℝ) (hab : a < b) :
    ∀ᶠ u : ℝ in atTop, C*u^r*Real.exp (a*u) ≤ Real.exp (b*u) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero r (b-a) (sub_pos.mpr hab)).const_mul C
  have hev : ∀ᶠ u : ℝ in atTop, C*(u^r*Real.exp (-(b-a)*u)) ≤ 1 :=
    ht.eventually (gt_mem_nhds (by norm_num : C*0 < (1 : ℝ))) |>.mono (fun _ h => h.le)
  filter_upwards [hev] with u hu
  have hm := mul_le_mul_of_nonneg_right hu (Real.exp_pos (b*u)).le
  have he : (C*(u^r*Real.exp (-(b-a)*u)))*Real.exp (b*u)=C*u^r*Real.exp (a*u) := by
    rw [mul_assoc C, mul_assoc (u^r),← Real.exp_add]
    have hh : -(b-a)*u+b*u=a*u := by ring
    rw [hh]
    ring
  rw [he,one_mul] at hm
  exact hm

theorem power_exp_vs_scale (C r a d : ℝ) (hd : 0 < d) (ha : a < d/2) :
    ∀ᶠ u : ℝ in atTop, ∀ A : ℝ, 0 < A → d*u ≤ Real.log A →
      C*u^r*Real.exp (a*u) ≤ A*Real.exp (-(d/2)*u) := by
  filter_upwards [power_exp_le_eventually C r a (d/2) ha] with u hu
  intro A hA hlog
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hA] at he
  have hm := mul_le_mul_of_nonneg_right he (Real.exp_pos (-(d/2)*u)).le
  have hh : Real.exp (d*u)*Real.exp (-(d/2)*u)=Real.exp ((d/2)*u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hh] at hm
  exact hu.trans hm

end
end SilverAudit.ExponentialDominance
