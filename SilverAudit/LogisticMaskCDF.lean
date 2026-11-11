-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.LogisticRemainderDecay

namespace SilverAudit.Transport
noncomputable section
set_option maxHeartbeats 9000000

def scalarCollarMask (J : ℕ) (p : ℕ → ℝ) (τ0 ell r : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (J+1),if τ0+j*ell<r then p j else 0

theorem scalarCollarMask_cdf (J : ℕ) (F : ℕ → ℝ) (τ0 ell r : ℝ) (hell : 0<ell) :
    scalarCollarMask J (collarProbability J F) τ0 ell r=
      collarCDF J F (min (J+1) ⌈(r-τ0)/ell⌉₊) := by
  classical
  have hiff (j : ℕ) : τ0+j*ell<r ↔ j<⌈(r-τ0)/ell⌉₊ := by
    rw [Nat.lt_ceil,lt_div_iff₀ hell]
    constructor <;> intro h <;> linarith only [h]
  unfold scalarCollarMask
  simp_rw [hiff]
  rw [← Finset.sum_filter]
  have hfilter : (Finset.range (J+1)).filter (fun j => j<⌈(r-τ0)/ell⌉₊)=
      Finset.range (min (J+1) ⌈(r-τ0)/ell⌉₊) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range,lt_min_iff]
  rw [hfilter,collarProbability_prefix]

/-- Exact boundary-aware comparison between the source discrete mask and
the continuous logistic profile, with just the two endpoint tails. -/
theorem logistic_scalar_mask_bounds (J : ℕ) (s τ0 ell r : ℝ) (hJ : 1 ≤ J)
    (hs : 0 ≤ s) (hell : 0<ell) :
    let mid := (τ0+(τ0+J*ell))/2
    let F := logisticCollarCDF s τ0 ell mid
    let H := scalarCollarMask J (collarProbability J F) τ0 ell r
    let Fr := Real.sigmoid (s*(r-mid))
    let rem := Real.exp (-s*((J:ℝ)*ell/2-ell))
    Real.exp (-s*ell)*Fr-rem ≤ H ∧ H ≤ Fr+rem := by
  dsimp only
  let mid := (τ0+(τ0+J*ell))/2
  let F := logisticCollarCDF s τ0 ell mid
  let H := scalarCollarMask J (collarProbability J F) τ0 ell r
  let Fr := Real.sigmoid (s*(r-mid))
  let rem := Real.exp (-s*((J:ℝ)*ell/2-ell))
  have hrem : 0 ≤ rem := Real.exp_nonneg _
  have hFr : 0 ≤ Fr ∧ Fr ≤ 1 := ⟨Real.sigmoid_nonneg _,Real.sigmoid_le_one _⟩
  have hexp : Real.exp (-s*ell) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hs hell.le])
  have hFrscale : Real.exp (-s*ell)*Fr ≤ Fr := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp hFr.1
  obtain ⟨hfirst,hlast⟩ := logistic_collar_endpoint_bounds J s τ0 ell hJ hs hell.le
  rw [collarProbability_first J _ hJ] at hfirst
  rw [collarProbability_last J _ hJ] at hlast
  have hCDF := scalarCollarMask_cdf J F τ0 ell r hell
  by_cases hlow : r ≤ τ0
  · have hceil : ⌈(r-τ0)/ell⌉₊=0 := Nat.ceil_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hell.le)
    have hH : H=0 := by simpa only [hceil,min_zero,collarCDF_zero] using hCDF
    have hF : Fr ≤ F 0 := by
      apply Real.sigmoid_monotone
      simp only [Nat.cast_zero,zero_mul,add_zero]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hlow mid) hs
    change Real.exp (-s*ell)*Fr-rem ≤ H ∧ H ≤ Fr+rem
    rw [hH]
    constructor <;> linarith only [hFrscale,hF,hfirst,hFr.1,hrem]
  · by_cases hhigh : τ0+J*ell<r
    · have hceil : J+1 ≤ ⌈(r-τ0)/ell⌉₊ := by
        have hh : J<⌈(r-τ0)/ell⌉₊ := Nat.lt_ceil.mpr ((lt_div_iff₀ hell).mpr (by linarith only [hhigh]))
        omega
      have hH : H=1 := by simpa only [min_eq_left hceil,collarCDF_top] using hCDF
      have hF : F (J-1) ≤ Fr := by
        apply Real.sigmoid_monotone
        have hj : ((J-1:ℕ):ℝ) ≤ J := by exact_mod_cast Nat.sub_le J 1
        have hh := mul_le_mul_of_nonneg_right hj hell.le
        nlinarith only [mul_le_mul_of_nonneg_left (show τ0+(J-1:ℕ)*ell-mid ≤ r-mid by nlinarith only [hh,hhigh]) hs]
      change Real.exp (-s*ell)*Fr-rem ≤ H ∧ H ≤ Fr+rem
      rw [hH]
      constructor <;> linarith only [hFrscale,hFr.2,hrem,hF,hlast]
    · let N := ⌈(r-τ0)/ell⌉₊
      have hNpos : 0<N := Nat.ceil_pos.mpr (div_pos (sub_pos.mpr (lt_of_not_ge hlow)) hell)
      have hNJ : N ≤ J := Nat.ceil_le.mpr ((div_le_iff₀ hell).mpr (by linarith only [le_of_not_gt hhigh]))
      have hH : H=F (N-1) := by
        rw [min_eq_right (hNJ.trans (Nat.le_succ _))] at hCDF
        simpa only [collarCDF,if_neg (by omega : N ≠ 0),if_pos hNJ] using hCDF
      have hNminus : N-1<N := by omega
      have hbinLow : τ0+(N-1:ℕ)*ell<r := by
        have hh := (lt_div_iff₀ hell).mp (Nat.lt_ceil.mp hNminus)
        linarith only [hh]
      have hbinHi : r ≤ τ0+(N:ℝ)*ell := by
        have hh := (div_le_iff₀ hell).mp (Nat.le_ceil ((r-τ0)/ell))
        linarith only [hh]
      have hNcast : ((N-1:ℕ):ℝ)+1=(N:ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
      rw [← hNcast] at hbinHi
      have hFup : F (N-1) ≤ Fr := Real.sigmoid_monotone
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hbinLow.le mid) hs)
      have hFdown : Fr ≤ Real.exp (s*ell)*F (N-1) := by
        have harg : s*(r-mid) ≤ s*(τ0+(N-1:ℕ)*ell-mid)+s*ell := by
          have hh := mul_le_mul_of_nonneg_left (show r-mid ≤ τ0+(N-1:ℕ)*ell-mid+ell by nlinarith only [hbinHi]) hs
          nlinarith only [hh]
        exact (Real.sigmoid_monotone harg).trans (sigmoid_shift_le _ _ (mul_nonneg hs hell.le))
      have hscaled := mul_le_mul_of_nonneg_left hFdown (Real.exp_nonneg (-s*ell))
      have hcancel : Real.exp (-s*ell)*Real.exp (s*ell)=1 := by rw [← Real.exp_add]; simp
      rw [← mul_assoc,hcancel,one_mul] at hscaled
      change Real.exp (-s*ell)*Fr-rem ≤ H ∧ H ≤ Fr+rem
      rw [hH]
      constructor <;> linarith only [hscaled,hFup,hrem]

end
end SilverAudit.Transport
