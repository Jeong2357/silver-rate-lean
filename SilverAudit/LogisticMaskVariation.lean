-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.LogisticMaskCDF

namespace SilverAudit.Transport
noncomputable section
set_option maxHeartbeats 10000000

/-- The literal discrete logistic mask varies by O(epsilon) times the
comparison mask, plus the explicit two-endpoint tail error. -/
theorem logistic_scalar_mask_variation (J n : ℕ) (s τ0 ell r q ε : ℝ)
    (hJ : 1 ≤ J) (hs : 0 ≤ s) (hell : 0<ell) (hε : 0 ≤ ε) (hε1 : ε ≤ 1/2)
    (hslope : s*ell*((n:ℝ)+1) ≤ ε) (hdist : |r-q| ≤ (n:ℝ)*ell) :
    let mid := (τ0+(τ0+J*ell))/2
    let F := logisticCollarCDF s τ0 ell mid
    let H := fun x => scalarCollarMask J (collarProbability J F) τ0 ell x
    let rem := Real.exp (-s*((J:ℝ)*ell/2-ell))
    |H r-H q| ≤ 2*ε*H q+4*rem := by
  let mid := (τ0+(τ0+J*ell))/2
  let F := logisticCollarCDF s τ0 ell mid
  let H := fun x => scalarCollarMask J (collarProbability J F) τ0 ell x
  let f := fun x => Real.sigmoid (s*(x-mid))
  let rem := Real.exp (-s*((J:ℝ)*ell/2-ell))
  let a := s*ell*((n:ℝ)+1)
  let D := s*(n:ℝ)*ell
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hrem : 0 ≤ rem := Real.exp_nonneg _
  have hpoint (x : ℝ) : Real.exp (-s*ell)*f x-rem ≤ H x ∧ H x ≤ f x+rem :=
    logistic_scalar_mask_bounds J s τ0 ell x hJ hs hell
  have hHnonneg (x : ℝ) : 0 ≤ H x := by
    change 0 ≤ scalarCollarMask J (collarProbability J F) τ0 ell x
    rw [scalarCollarMask_cdf J F τ0 ell x hell]
    exact (collarCDF_bounds J F (logisticCollarCDF_bounds _ _ _ _) _).1
  have hcancel : Real.exp (s*ell)*Real.exp (-s*ell)=1 := by rw [← Real.exp_add]; simp
  have hprofile (x : ℝ) : f x ≤ Real.exp (s*ell)*(H x+rem) := by
    have hh := mul_le_mul_of_nonneg_left (show Real.exp (-s*ell)*f x ≤ H x+rem by linarith only [(hpoint x).1])
      (Real.exp_nonneg (s*ell))
    rwa [← mul_assoc,hcancel,one_mul] at hh
  have hgrowth : ∀ x y : ℝ,|x-y| ≤ (n:ℝ)*ell → H x ≤ Real.exp a*H y+(Real.exp a+1)*rem := by
    intro x y hxy
    have harg : s*(x-mid) ≤ s*(y-mid)+D := by
      have hh := mul_le_mul_of_nonneg_left (abs_le.mp hxy).2 hs
      dsimp only [D]
      nlinarith only [hh]
    have hratio : f x ≤ Real.exp D*f y := (Real.sigmoid_monotone harg).trans (sigmoid_shift_le _ _ hD)
    have hh := mul_le_mul_of_nonneg_left (hprofile y) (Real.exp_nonneg D)
    have heq : Real.exp D*Real.exp (s*ell)=Real.exp a := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [a,D]
      ring
    rw [← mul_assoc,heq] at hh
    nlinarith only [(hpoint x).2,hratio,hh]
  have hupper := hgrowth r q hdist
  have hreverse := hgrowth q r (by rwa [abs_sub_comm])
  have hneg : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  have hnegLower : 1-ε ≤ Real.exp (-a) := by
    have hh := Real.add_one_le_exp (-a)
    linarith only [hh,hslope]
  have hapos : |a| ≤ 1 := by rw [abs_of_nonneg ha]; linarith only [hslope,hε1]
  have hEa : Real.exp a-1 ≤ 2*ε := by
    have hh := (le_abs_self _).trans (Real.abs_exp_sub_one_le hapos)
    rw [abs_of_nonneg ha] at hh
    linarith only [hh,hslope]
  have hEa2 : Real.exp a+1 ≤ 3 := by linarith only [hEa,hε1]
  have hupperH := mul_le_mul_of_nonneg_right hEa (hHnonneg q)
  have hupperR := mul_le_mul_of_nonneg_right hEa2 hrem
  have hcancel' : Real.exp (-a)*Real.exp a=1 := by rw [← Real.exp_add]; simp
  have hlow := mul_le_mul_of_nonneg_left hreverse (Real.exp_nonneg (-a))
  have hlowEq : Real.exp (-a)*(Real.exp a*H r+(Real.exp a+1)*rem)=H r+(1+Real.exp (-a))*rem := by
    calc
      _ = (Real.exp (-a)*Real.exp a)*H r+((Real.exp (-a)*Real.exp a)+Real.exp (-a))*rem := by ring
      _ = _ := by rw [hcancel',one_mul]
  rw [hlowEq] at hlow
  have hlowH := mul_le_mul_of_nonneg_right hnegLower (hHnonneg q)
  have hlowR := mul_le_mul_of_nonneg_right (show 1+Real.exp (-a) ≤ 2 by linarith only [hneg]) hrem
  have hεH : 0 ≤ ε*H q := mul_nonneg hε (hHnonneg q)
  change |H r-H q| ≤ 2*ε*H q+4*rem
  apply abs_le.mpr
  constructor <;> nlinarith only [hupper,hupperH,hupperR,hlow,hlowH,hlowR,hεH,hrem]

end
end SilverAudit.Transport
