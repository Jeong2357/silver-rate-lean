-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CartesianRefinementGain

namespace SilverAudit.Bands
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2800000

def shadowMass (ν a b : ℝ) : ℝ := (Real.exp (ν*b)-Real.exp (ν*a))/ν

theorem shadowMass_positive (ν a b : ℝ) (hν : 0 < ν) (hab : a < b) : 0 < shadowMass ν a b :=
  div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab hν))) hν

/-- Exact exponential mass of a translated shadow interval. -/
theorem integral_shadow_mass (ν y a b : ℝ) (hν : ν ≠ 0) :
    (∫ s in y+a..y+b,Real.exp (ν*s))=shadowMass ν a b*Real.exp (ν*y) := by
  rw [integral_exp_linear ν (y+a) (y+b) hν]
  unfold shadowMass
  rw [mul_add,mul_add,Real.exp_add,Real.exp_add]
  ring

theorem intervalIntegrable_indicator_Ioc (f : ℝ → ℝ) (L H l r : ℝ)
    (hf : IntervalIntegrable f volume L H) :
    IntervalIntegrable ((Ioc l r).indicator f) volume L H :=
  ⟨hf.1.indicator measurableSet_Ioc,hf.2.indicator measurableSet_Ioc⟩

/-- A shadow inside the integration interval can be integrated on its own
literal support, including the endpoint conventions used by threshold cuts. -/
theorem integral_shadow_indicator (f : ℝ → ℝ) (L H l r : ℝ)
    (hLl : L ≤ l) (hlr : l ≤ r) (hrH : r ≤ H) :
    (∫ y in L..H,(Ioc l r).indicator f y)=∫ y in l..r,f y := by
  have hLH := hLl.trans (hlr.trans hrH)
  have hsub : Ioc l r ⊆ Ioc L H := Ioc_subset_Ioc hLl hrH
  rw [intervalIntegral.integral_of_le hLH,MeasureTheory.integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr hsub,
    ← intervalIntegral.integral_of_le hlr]

def activeShadows (n : ℕ) (t : Fin n → ℝ) (a b y : ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => t i+a<y ∧ y ≤ t i+b)

theorem activeShadows_sum (n : ℕ) (t g : Fin n → ℝ) (a b y : ℝ) :
    (∑ i ∈ activeShadows n t a b y,g i)=∑ i : Fin n,(Ioc (t i+a) (t i+b)).indicator (fun _ => g i) y := by
  unfold activeShadows
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Set.indicator,mem_Ioc]

/-- Finite sum/integral interchange for all actual translated shadows. -/
theorem integral_activeShadows_sum (n : ℕ) (t g : Fin n → ℝ) (ν a b l r : ℝ)
    (hν : ν ≠ 0) (hab : a ≤ b) (ht : ∀ i,t i ∈ Icc l r) :
    (∫ y in l+a..r+b,Real.exp (ν*y)*(∑ i ∈ activeShadows n t a b y,g i))=
      shadowMass ν a b*(∑ i : Fin n,Real.exp (ν*t i)*g i) := by
  have he : Continuous (fun y : ℝ => Real.exp (ν*y)) := by fun_prop
  have hi : ∀ i : Fin n,IntervalIntegrable (fun y => Real.exp (ν*y)*
      (Ioc (t i+a) (t i+b)).indicator (fun _ => g i) y) volume (l+a) (r+b) := by
    intro i
    exact (intervalIntegrable_indicator_Ioc _ _ _ _ _ intervalIntegrable_const).continuousOn_mul he.continuousOn
  have hfun : (fun y => Real.exp (ν*y)*(∑ i ∈ activeShadows n t a b y,g i))=
      (fun y => ∑ i : Fin n,Real.exp (ν*y)*(Ioc (t i+a) (t i+b)).indicator (fun _ => g i) y) := by
    funext y
    rw [activeShadows_sum,Finset.mul_sum]
  rw [hfun,intervalIntegral.integral_finsetSum (fun i hi' => hi i),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi'
  have hpoint : (fun y => Real.exp (ν*y)*(Ioc (t i+a) (t i+b)).indicator (fun _ => g i) y)=
      (Ioc (t i+a) (t i+b)).indicator (fun y => Real.exp (ν*y)*g i) := by
    funext y
    by_cases hy : y ∈ Ioc (t i+a) (t i+b) <;> simp [hy]
  rw [hpoint,integral_shadow_indicator _ _ _ _ _ (by linarith [(ht i).1]) (by linarith) (by linarith [(ht i).2]),
    intervalIntegral.integral_mul_const,integral_shadow_mass ν (t i) a b hν]
  ring

theorem activeShadows_weighted_integrable (n : ℕ) (t g : Fin n → ℝ) (ν a b L H : ℝ) :
    IntervalIntegrable (fun y => Real.exp (ν*y)*(∑ i ∈ activeShadows n t a b y,g i)) volume L H := by
  have he : Continuous (fun y : ℝ => Real.exp (ν*y)) := by fun_prop
  have hs : ∀ i : Fin n,IntervalIntegrable (fun y =>
      Real.exp (ν*y)*(Ioc (t i+a) (t i+b)).indicator (fun _ => g i) y) volume L H := by
    intro i
    exact (intervalIntegrable_indicator_Ioc _ _ _ _ _ intervalIntegrable_const).continuousOn_mul he.continuousOn
  apply (IntervalIntegrable.sum Finset.univ (fun i hi => hs i)).congr
  intro y hy
  simp only [Finset.sum_apply,activeShadows_sum,Finset.mul_sum]

end
end SilverAudit.Bands
