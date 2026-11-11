-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.SplitAccounting

namespace SilverAudit.Bands
open Silver SilverAudit.SignedIntervals
noncomputable section
set_option maxHeartbeats 1000000

theorem log_close_mass (a t η : ℝ) (ha : 0 < a) (ht : 0 < t) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hlog : |Real.log (a/(rho*t))| ≤ η) : |a/t-rho| ≤ 2*rho*η := by
  have hfrac : 0 < a/(rho*t) := div_pos ha (mul_pos rho_positive ht)
  have hexp := Real.abs_exp_sub_one_le (hlog.trans hη1)
  have he : a/t-rho=rho*(Real.exp (Real.log (a/(rho*t)))-1) := by
    rw [Real.exp_log hfrac]
    field_simp [ht.ne',rho_positive.ne'] <;> ring
  rw [he,abs_mul,abs_of_pos rho_positive]
  nlinarith [mul_le_mul_of_nonneg_left (hexp.trans (mul_le_mul_of_nonneg_left hlog (by norm_num))) rho_positive.le]

theorem log_distance_components (a b t η : ℝ) (hη : 0 ≤ η)
    (hlog : (Real.log (a/(rho*t)))^2+(Real.log (b/(rho*t)))^2 ≤ η^2) :
    |Real.log (a/(rho*t))| ≤ η ∧ |Real.log (b/(rho*t))| ≤ η := by
  have h1 := sq_abs (Real.log (a/(rho*t)))
  have h2 := sq_abs (Real.log (b/(rho*t)))
  constructor <;> nlinarith [abs_nonneg (Real.log (a/(rho*t))),abs_nonneg (Real.log (b/(rho*t))),
    sq_nonneg (Real.log (a/(rho*t))),sq_nonneg (Real.log (b/(rho*t)))]

def goodMassConstant : ℝ := 4*rho+1

theorem goodMassConstant_positive : 0 < goodMassConstant := by unfold goodMassConstant; linarith [rho_positive]

/-- Explicit constants replace the O(eta) claim for the padded parent mass. -/
theorem good_parent_mass (a b t z ell η : ℝ) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hlog : (Real.log (a/(rho*t)))^2+(Real.log (b/(rho*t)))^2 ≤ η^2)
    (hell : 0 ≤ ell ∧ ell ≤ η*t) (hdef : z=a+b+t-ell) :
    |a/t-rho| ≤ 2*rho*η ∧ |b/t-rho| ≤ 2*rho*η ∧ |z/t-rho^2| ≤ goodMassConstant*η := by
  obtain ⟨hlogA,hlogB⟩ := log_distance_components a b t η hη hlog
  have hA := log_close_mass a t η ha ht hη hη1 hlogA
  have hB := log_close_mass b t η hb ht hη hη1 hlogB
  have hD : 0 ≤ ell/t ∧ ell/t ≤ η := ⟨div_nonneg hell.1 ht.le,(div_le_iff₀ ht).mpr hell.2⟩
  refine ⟨hA,hB,?_⟩
  have he : z/t-rho^2=(a/t-rho)+(b/t-rho)-(ell/t) := by
    rw [hdef,rho_square]
    field_simp [ht.ne'] <;> ring
  rw [he]
  have hsum := abs_add_le (a/t-rho) (b/t-rho)
  have hdiff := abs_add_le ((a/t-rho)+(b/t-rho)) (-(ell/t))
  rw [abs_neg,abs_of_nonneg hD.1] at hdiff
  change |(a/t-rho)+(b/t-rho)-ell/t| ≤ |(a/t-rho)+(b/t-rho)|+ell/t at hdiff
  unfold goodMassConstant
  linarith

/-- On a good signed pivot the capped deficit equals the complete left debt. -/
theorem good_deficit_is_debt (d x t ell η : ℝ) (ht : 0 < t) (hxt : t ≤ x)
    (hη : η < 1) (hell : ell=min d x) (hsmall : ell ≤ η*t) : ell=d := by
  by_cases hd : d ≤ x
  · rw [hell,min_eq_left hd]
  · have he : ell=x := by rw [hell,min_eq_right (le_of_not_ge hd)]
    have hprod := mul_lt_mul_of_pos_right hη ht
    linarith

/-- The first two conclusions of the good-edges lemma for the actual signed
padded masses, without a stationary or mass-comparison assumption. -/
theorem good_padded_mass (L R : List ℝ) (h B Λ η : ℝ) (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hh : B < h)
    (hη : 0 ≤ η) (hηmax : η ≤ 1/2)
    (hlog : (Real.log ((prefixMax L+B)/(rho*(h-B))))^2+
      (Real.log ((prefixMax R+B+Λ)/(rho*(h-B))))^2 ≤ η^2)
    (hsmall : min (drawdown L) (h+prefixMax R) ≤ η*(h-B)) :
    min (drawdown L) (h+prefixMax R)=drawdown L ∧
    |(prefixMax (L++h::R)+B+Λ)/(h-B)-rho^2| ≤ goodMassConstant*η := by
  obtain ⟨ha,hb,ht,haz,hz,hdef⟩ := padded_split_masses L R h B Λ hB hΛ hh
  have hmin0 : 0 ≤ min (drawdown L) (h+prefixMax R) := le_min (drawdown_nonneg L)
    (by have := prefixMax_nonneg R; linarith)
  refine ⟨good_deficit_is_debt _ _ _ _ η ht (by have := prefixMax_nonneg R; linarith)
    (by linarith) rfl hsmall,?_⟩
  apply (good_parent_mass _ _ _ _ _ η ha hb ht hη (by linarith) hlog ⟨hmin0,hsmall⟩ _).2.2
  linarith

theorem good_terminal_bound (b t h Λ η : ℝ) (hb : 0 < b) (ht : 0 < t) (hth : t ≤ h)
    (hΛ : Λ ≤ b) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hlog : |Real.log (b/(rho*t))| ≤ η) :
    Λ ≤ 3*rho*h := by
  have hm := log_close_mass b t η hb ht hη hη1 hlog
  have hu := (abs_le.mp hm).2
  have hbdiv : b/t ≤ 3*rho := by nlinarith [mul_nonneg rho_positive.le (sub_nonneg.mpr hη1)]
  have hbt := (div_le_iff₀ ht).mp hbdiv
  have hht := mul_le_mul_of_nonneg_left hth (by linarith [rho_positive] : 0 ≤ 3*rho)
  linarith

end
end SilverAudit.Bands
