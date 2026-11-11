-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.BandBudgetsLemma

namespace SilverAudit.Bands
open Silver Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 4000000

/-- For a sufficiently small pivot, the excess pays a fixed fraction of
the decrease from the parent power to the larger child power. The proof
uses the already verified scalar minimum and its power/logarithm barrier. -/
theorem unit_small_pivot_descent : ∃ M c : ℝ,0<M ∧ 0<c ∧
    ∀ l m z : ℝ,0<l → 0<m → l ≤ m → m ≤ z → z ≤ l+m+1 → M ≤ m →
      c*(z^nu-m^nu) ≤ unitExcess l m z := by
  let d := (1-nu)/2
  have hd : 0<d := by dsimp [d]; linarith [nu_lt_one]
  obtain ⟨L0,hL0⟩ := eventually_atTop.mp ((powerLogBarrier_tendsto d nu coefficient hd).eventually_ge_atTop 0)
  let L := max 1 L0
  have hL : 1 ≤ L := le_max_left _ _
  have hνneg : 0<1-nu := by linarith [nu_lt_one]
  have hzero : Tendsto (fun m : ℝ => nu*(L+1)*m^(nu-1)) atTop (𝓝 0) := by
    have hh := (tendsto_rpow_neg_atTop hνneg).const_mul (nu*(L+1))
    simpa only [neg_sub,zero_sub,mul_zero] using hh
  obtain ⟨M0,hM0⟩ := eventually_atTop.mp (hzero.eventually_le_const (by linarith [minimum_positive] : 0<minimum/2))
  let M := max 1 M0
  let c := min 1 (d/2)
  have hc : 0<c := lt_min (by norm_num) (div_pos hd (by norm_num))
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcd : c ≤ d/2 := min_le_right _ _
  refine ⟨M,c,by dsimp [M]; linarith [le_max_left (1:ℝ) M0],hc,?_⟩
  intro l m z hl hm hlm hmz hz hMm
  have hz0 : 0<z := hm.trans_le hmz
  have hdelta : 0 ≤ z^nu-m^nu := sub_nonneg.mpr (Real.rpow_le_rpow hm.le hmz nu_positive.le)
  have hlogs : Real.log m ≤ Real.log z := Real.log_le_log hm hmz
  have hEbase : scalarPotential l-(z^nu-m^nu) ≤ unitExcess l m z := by
    unfold unitExcess scalarPotential
    nlinarith only [mul_le_mul_of_nonneg_left hlogs coefficient_positive.le]
  have hdeltaBound : z^nu-m^nu ≤ l^nu+1 := by
    have hp := Real.rpow_le_rpow hz0.le hz nu_positive.le
    have ha := Real.rpow_add_le_add_rpow (add_nonneg hl.le hm.le) (by norm_num : (0:ℝ)≤1) nu_positive.le nu_lt_one.le
    have hb := Real.rpow_add_le_add_rpow hl.le hm.le nu_positive.le nu_lt_one.le
    rw [Real.one_rpow] at ha
    nlinarith only [hp,ha,hb]
  by_cases hlL : L ≤ l
  · have hbar := hL0 l ((le_max_right _ _).trans hlL)
    unfold powerLogBarrier at hbar
    have hdef := powerDefect_lower l m z hl hm hz hz0.le
    rw [min_eq_left hlm] at hdef
    have hgain : -Real.log l ≤ unitGain l m z := by
      unfold unitGain
      rw [Real.log_div hz0.ne' (mul_pos hl hm).ne',Real.log_mul hl.ne' hm.ne']
      linarith only [hlogs]
    have hform := unitExcess_formula l m z hl hm hz0
    have hElower : d*l^nu ≤ unitExcess l m z := by
      have hg := mul_le_mul_of_nonneg_left hgain coefficient_positive.le
      dsimp only [d] at *
      nlinarith only [hbar,hdef,hform,hg]
    have hlpow : 1 ≤ l^nu := Real.one_le_rpow (hL.trans hlL) nu_positive.le
    have htwice : z^nu-m^nu ≤ 2*l^nu := by linarith
    have hmul := mul_le_mul_of_nonneg_left htwice hc.le
    have hmul' := mul_le_mul_of_nonneg_right hcd (Real.rpow_nonneg hl.le nu)
    nlinarith only [hmul,hmul',hElower]
  · have hlL' : l ≤ L := (lt_of_not_ge hlL).le
    have hincr := power_increment l m hl hm
    have hpow := Real.rpow_le_rpow hz0.le hz nu_positive.le
    have hsmall := hM0 m ((le_max_right _ _).trans hMm)
    have hfactor := mul_le_mul_of_nonneg_right hlL' (mul_nonneg nu_positive.le (Real.rpow_nonneg hm.le (nu-1)))
    have hdeltaSmall : z^nu-m^nu ≤ minimum/2 := by nlinarith only [hincr,hpow,hsmall,hfactor]
    have hmin := scalarPotential_lower l hl
    have hEdelta : z^nu-m^nu ≤ unitExcess l m z := by linarith only [hEbase,hmin,hdeltaSmall]
    exact (mul_le_mul_of_nonneg_right hc1 hdelta).trans (by simpa only [one_mul] using hEdelta)

theorem excess_nonnegative (a b t z : ℝ) (ha : 0<a) (hb : 0<b) (ht : 0<t)
    (haz : a ≤ z) (hz : z ≤ a+b+t) : 0 ≤ excess a b t z := by
  have hz0 := ha.trans_le haz
  have hh := unitExcess_nonnegative (a/t) (b/t) (z/t) (div_pos ha ht) (div_pos hb ht)
    (div_le_div_of_nonneg_right haz ht.le) (by
      apply (div_le_iff₀ ht).mpr
      have heq : (a/t+b/t+1)*t=a+b+t := by field_simp <;> ring
      rwa [heq])
  rw [excess_normalize a b t z ha hb ht hz0] at hh
  simpa only [zero_mul] using (le_div_iff₀ (Real.rpow_pos_of_pos ht nu)).mp hh

/-- Scaled coercivity, including the signed case where the larger child
already exceeds its parent and the positive power decrease is zero. -/
theorem small_pivot_descent : ∃ M c : ℝ,0<M ∧ 0<c ∧
    ∀ a b t z : ℝ,0<a → 0<b → 0<t → a ≤ z → z ≤ a+b+t →
      M*t ≤ max a b → c*max (z^nu-(max a b)^nu) 0 ≤ excess a b t z := by
  obtain ⟨M,c,hM,hc,hbound⟩ := unit_small_pivot_descent
  refine ⟨M,c,hM,hc,fun a b t z ha hb ht haz hz hsmall => ?_⟩
  have hz0 := ha.trans_le haz
  have hm : 0<max a b := ha.trans_le (le_max_left _ _)
  by_cases hmz : max a b ≤ z
  · have hnorm : c*((z/t)^nu-(max a b/t)^nu) ≤ unitExcess (a/t) (b/t) (z/t) := by
      have hbig : M ≤ max a b/t := (le_div_iff₀ ht).mpr hsmall
      have hz' : z/t ≤ a/t+b/t+1 := by
        apply (div_le_iff₀ ht).mpr
        have heq : (a/t+b/t+1)*t=a+b+t := by field_simp <;> ring
        rwa [heq]
      rcases le_total a b with hab | hba
      · have hh := hbound (a/t) (b/t) (z/t) (div_pos ha ht) (div_pos hb ht)
          (div_le_div_of_nonneg_right hab ht.le) (div_le_div_of_nonneg_right (by simpa [max_eq_right hab] using hmz) ht.le)
          hz' (by simpa only [max_eq_right hab] using hbig)
        simpa only [max_eq_right hab] using hh
      · have hh := hbound (b/t) (a/t) (z/t) (div_pos hb ht) (div_pos ha ht)
          (div_le_div_of_nonneg_right hba ht.le) (div_le_div_of_nonneg_right (by simpa [max_eq_left hba] using hmz) ht.le)
          (by nlinarith only [hz']) (by simpa only [max_eq_left hba] using hbig)
        simpa only [max_eq_left hba,unitExcess,add_comm] using hh
    rw [excess_normalize a b t z ha hb ht hz0,Real.div_rpow hz0.le ht.le,Real.div_rpow hm.le ht.le] at hnorm
    have hpow : 0 ≤ z^nu-(max a b)^nu := sub_nonneg.mpr (Real.rpow_le_rpow hm.le hmz nu_positive.le)
    rw [max_eq_left hpow]
    have hmul := mul_le_mul_of_nonneg_right hnorm (Real.rpow_nonneg ht.le nu)
    have htν : t^nu ≠ 0 := (Real.rpow_pos_of_pos ht nu).ne'
    have heq : c*(z^nu/t^nu-(max a b)^nu/t^nu)*t^nu=c*(z^nu-(max a b)^nu) := by field_simp
    simpa only [heq,div_mul_cancel₀ _ htν] using hmul
  · have hpow : z^nu-(max a b)^nu ≤ 0 := sub_nonpos.mpr
      (Real.rpow_le_rpow hz0.le (le_of_not_ge hmz) nu_positive.le)
    rw [max_eq_right hpow,mul_zero]
    exact excess_nonnegative a b t z ha hb ht haz hz

end
end SilverAudit.Bands
