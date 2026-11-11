-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.StrictRankThreshold

namespace SilverAudit.Bands
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2200000

def jumpLog (g t : ℕ → ℝ) (n : ℕ) (z y : ℝ) : ℝ :=
  z-∑ i ∈ Finset.range n,(Iic (t i)).indicator (fun _ => g i) y

theorem intervalIntegrable_indicator_Iic (f : ℝ → ℝ) (l h t : ℝ)
    (hf : IntervalIntegrable f volume l h) :
    IntervalIntegrable ((Iic t).indicator f) volume l h :=
  ⟨hf.1.indicator measurableSet_Iic,hf.2.indicator measurableSet_Iic⟩

theorem jumpLog_integrable (g t : ℕ → ℝ) (n : ℕ) (z l h : ℝ) :
    IntervalIntegrable (jumpLog g t n z) volume l h := by
  apply IntervalIntegrable.sub intervalIntegrable_const
  apply (IntervalIntegrable.sum (Finset.range n)
    (fun i hi => intervalIntegrable_indicator_Iic (fun _ => g i) l h (t i) intervalIntegrable_const)).congr
  intro y hy
  simp only [Finset.sum_apply]

theorem weighted_jumpLog_integrable (g t : ℕ → ℝ) (n : ℕ) (ν z l h : ℝ) :
    IntervalIntegrable (fun y => Real.exp (ν*y)*jumpLog g t n z y) volume l h := by
  have he : Continuous (fun y : ℝ => Real.exp (ν*y)) := by fun_prop
  exact (jumpLog_integrable g t n z l h).continuousOn_mul he.continuousOn

theorem weighted_jumpLog_positive_integrable (g t : ℕ → ℝ) (n : ℕ) (ν z l h : ℝ) :
    IntervalIntegrable (fun y => Real.exp (ν*y)*max (jumpLog g t n z y) 0) volume l h := by
  have hp : IntervalIntegrable (fun y => max (jumpLog g t n z y) 0) volume l h := by
    exact ⟨(jumpLog_integrable g t n z l h).1.pos_part,(jumpLog_integrable g t n z l h).2.pos_part⟩
  have he : Continuous (fun y : ℝ => Real.exp (ν*y)) := by fun_prop
  exact hp.continuousOn_mul he.continuousOn

/-- Exact finite sum/integral interchange, expressed using the explicit
monotone exponential kernel. -/
theorem integral_jumpLog_identity (g t : ℕ → ℝ) (n : ℕ) (ν z l h : ℝ)
    (hν : ν ≠ 0) (ht : ∀ i<n,t i ∈ Icc l h) :
    (∫ y in l..h,Real.exp (ν*y)*jumpLog g t n z y)=
      z*(Real.exp (ν*h)-Real.exp (ν*l))/ν-
        ∑ i ∈ Finset.range n,exponentialKernel ν l (t i)*(Real.exp (ν*t i)*g i) := by
  have he : Continuous (fun y : ℝ => Real.exp (ν*y)) := by fun_prop
  have hi : ∀ i : ℕ,IntervalIntegrable
      (fun y => Real.exp (ν*y)*(Iic (t i)).indicator (fun _ => g i) y) volume l h := by
    intro i
    exact (intervalIntegrable_indicator_Iic _ _ _ _ intervalIntegrable_const).continuousOn_mul he.continuousOn
  have hfun : (fun y => Real.exp (ν*y)*jumpLog g t n z y)=
      (fun y => Real.exp (ν*y)*z-∑ i ∈ Finset.range n,
        Real.exp (ν*y)*(Iic (t i)).indicator (fun _ => g i) y) := by
    funext y
    simp only [jumpLog,mul_sub,Finset.mul_sum]
  have hsum : IntervalIntegrable (fun y => ∑ i ∈ Finset.range n,
      Real.exp (ν*y)*(Iic (t i)).indicator (fun _ => g i) y) volume l h := by
    apply (IntervalIntegrable.sum (Finset.range n) (fun i hi' => hi i)).congr
    intro y hy
    simp only [Finset.sum_apply]
  rw [hfun,intervalIntegral.integral_sub (he.intervalIntegrable _ _ |>.mul_const z)
    hsum,intervalIntegral.integral_finsetSum (fun i hi' => hi i),
    intervalIntegral.integral_mul_const,integral_exp_linear ν l h hν]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i hi'
    have hpoint : (fun y => Real.exp (ν*y)*(Iic (t i)).indicator (fun _ => g i) y)=
        (Iic (t i)).indicator (fun y => Real.exp (ν*y)*g i) := by
      funext y
      by_cases hy : y ∈ Iic (t i) <;> simp [hy]
    rw [hpoint]
    have hind := intervalIntegral.integral_indicator (f := fun y => Real.exp (ν*y)*g i)
      (μ := volume) (ht i (Finset.mem_range.mp hi'))
    change (∫ y in l..h,(Iic (t i)).indicator (fun y => Real.exp (ν*y)*g i) y)=_ at hind
    rw [hind,intervalIntegral.integral_mul_const,integral_exp_kernel ν l (t i) hν]
    ring

end
end SilverAudit.Bands
