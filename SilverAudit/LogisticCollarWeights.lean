-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CollarProbabilities

namespace SilverAudit.Transport
noncomputable section
set_option maxHeartbeats 7500000

theorem sigmoid_shift_le (x t : ℝ) (ht : 0 ≤ t) :
    Real.sigmoid (x+t) ≤ Real.exp t*Real.sigmoid x := by
  have ha : 0<1+Real.exp (-(x+t)) := by positivity
  have hb : 0<1+Real.exp (-x) := by positivity
  have hexp : Real.exp t*Real.exp (-(x+t))=Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hh : (1:ℝ)/(1+Real.exp (-(x+t))) ≤ Real.exp t/(1+Real.exp (-x)) := by
    apply (div_le_div_iff₀ ha hb).mpr
    rw [one_mul,mul_add,mul_one,hexp]
    linarith only [Real.one_le_exp_iff.mpr ht]
  simpa only [Real.sigmoid_def,one_div,div_eq_mul_inv,one_mul] using hh

theorem sigmoid_exp_upper (x : ℝ) : Real.sigmoid x ≤ Real.exp x := by
  have hh := mul_le_mul_of_nonneg_right (Real.sigmoid_le_one (-x)) (Real.exp_nonneg x)
  have hid : Real.sigmoid (-x)*Real.exp x=Real.sigmoid x := by
    simpa only [neg_neg] using Real.sigmoid_mul_rexp_neg (-x)
  simpa only [hid,one_mul] using hh

theorem sigmoid_increment_le (x t : ℝ) (ht : 0 ≤ t) :
    Real.sigmoid (x+t)-Real.sigmoid x ≤ (Real.exp t-1)*(1-Real.sigmoid (x+t)) := by
  have hh := sigmoid_shift_le (-(x+t)) t ht
  have heq : -(x+t)+t=-x := by ring
  rw [heq,Real.sigmoid_neg,Real.sigmoid_neg] at hh
  nlinarith only [hh]

def logisticCollarCDF (s τ0 ell mid : ℝ) (j : ℕ) : ℝ :=
  Real.sigmoid (s*(τ0+j*ell-mid))

theorem logisticCollarCDF_bounds (s τ0 ell mid : ℝ) (j : ℕ) :
    0 ≤ logisticCollarCDF s τ0 ell mid j ∧ logisticCollarCDF s τ0 ell mid j ≤ 1 :=
  ⟨Real.sigmoid_nonneg _,Real.sigmoid_le_one _⟩

theorem logisticCollarCDF_monotone (s τ0 ell mid : ℝ) (hs : 0 ≤ s) (hell : 0 ≤ ell) :
    Monotone (logisticCollarCDF s τ0 ell mid) := by
  intro i j hij
  apply Real.sigmoid_monotone
  have hh := mul_le_mul_of_nonneg_right (show (i : ℝ) ≤ j by exact_mod_cast hij) hell
  nlinarith only [mul_le_mul_of_nonneg_left hh hs]

theorem logisticCollarCDF_increment (s τ0 ell mid : ℝ) (hs : 0 ≤ s) (hell : 0 ≤ ell)
    (i : ℕ) (hi : 0 < i) :
    logisticCollarCDF s τ0 ell mid i-logisticCollarCDF s τ0 ell mid (i-1) ≤
      (Real.exp (s*ell)-1)*(1-logisticCollarCDF s τ0 ell mid i) := by
  have hh := sigmoid_increment_le (s*(τ0+(i-1:ℕ)*ell-mid)) (s*ell) (mul_nonneg hs hell)
  have heq : s*(τ0+(i-1:ℕ)*ell-mid)+s*ell=s*(τ0+i*ell-mid) := by
    have hi' : (i-1:ℕ)+1=i := by omega
    have hc := congrArg (fun n : ℕ => (n : ℝ)) hi'
    push_cast at hc
    rw [← hc]
    ring
  rw [heq] at hh
  exact hh

/-- Logistic increments have precisely the source small interior coefficient
relative to their remaining tail mass. -/
theorem logistic_collar_interior_coefficient (J : ℕ) (s τ0 ell mid γ : ℝ)
    (hs : 0 ≤ s) (hell : 0 ≤ ell) (hγ : Real.exp (s*ell)-1 ≤ γ)
    (i : ℕ) (hi0 : 0 < i) (hiJ : i < J) :
    collarProbability J (logisticCollarCDF s τ0 ell mid) i-
      γ*(∑ j ∈ Finset.range (J+1),if i<j then collarProbability J (logisticCollarCDF s τ0 ell mid) j else 0) ≤ 0 := by
  rw [collarProbability_interior J _ i hi0 hiJ,collarProbability_tail J _ i hiJ.le]
  have hCDF : collarCDF J (logisticCollarCDF s τ0 ell mid) (i+1)=logisticCollarCDF s τ0 ell mid i := by
    simp [collarCDF,show i+1 ≤ J by omega]
  rw [hCDF]
  have hh := logisticCollarCDF_increment s τ0 ell mid hs hell i hi0
  have hfactor := mul_le_mul_of_nonneg_right hγ (sub_nonneg.mpr (logisticCollarCDF_bounds s τ0 ell mid i).2)
  linarith only [hh,hfactor]

theorem logistic_collar_endpoint_bounds (J : ℕ) (s τ0 ell : ℝ) (hJ : 1 ≤ J)
    (hs : 0 ≤ s) (hell : 0 ≤ ell) :
    let mid := (τ0+(τ0+J*ell))/2
    let F := logisticCollarCDF s τ0 ell mid
    let rem := Real.exp (-s*((J:ℝ)*ell/2-ell))
    collarProbability J F 0 ≤ rem ∧ collarProbability J F J ≤ rem := by
  dsimp only
  rw [collarProbability_first J _ hJ,collarProbability_last J _ hJ]
  constructor
  · have hh := sigmoid_exp_upper (s*(τ0+(0:ℕ)*ell-(τ0+(τ0+J*ell))/2))
    have he : s*(τ0+(0:ℕ)*ell-(τ0+(τ0+J*ell))/2) ≤ -s*((J:ℝ)*ell/2-ell) := by
      push_cast
      nlinarith only [mul_nonneg hs hell]
    exact hh.trans (Real.exp_le_exp.mpr he)
  · unfold logisticCollarCDF
    rw [← Real.sigmoid_neg]
    have hc : ((J-1:ℕ):ℝ)=(J:ℝ)-1 := by
      have hh : ((J-1:ℕ):ℝ)+1=(J:ℝ) := by exact_mod_cast (Nat.sub_add_cancel hJ)
      linarith only [hh]
    have heq : -s*(τ0+(J-1:ℕ)*ell-(τ0+(τ0+J*ell))/2)=-s*((J:ℝ)*ell/2-ell) := by rw [hc]; ring
    rw [← neg_mul,heq]
    exact sigmoid_exp_upper _

end
end SilverAudit.Transport
