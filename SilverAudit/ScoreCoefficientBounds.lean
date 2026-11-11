-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.WeightsLemma

namespace SilverAudit.Transport
open Bands Tiles
noncomputable section
set_option maxHeartbeats 9000000

theorem high_depth_coefficient_bounds :
    (1/16:ℝ) ≤ 2+highDepthWeight 0/HighAffine.D.real ∧ 2+highDepthWeight 0/HighAffine.D.real ≤ 3 ∧
    (1/16:ℝ) ≤ 1+highDepthWeight 1/HighAffine.D.real ∧ 1+highDepthWeight 1/HighAffine.D.real ≤ 3 ∧
    (1/16:ℝ) ≤ highDepthWeight 2/HighAffine.D.real ∧ highDepthWeight 2/HighAffine.D.real ≤ 3 := by
  have hD : HighAffine.D.real=3+2*Real.sqrt 2 := by norm_num [HighAffine.D]; nlinarith [Q2.sqrt_two_sq]
  have hDp : 0<HighAffine.D.real := by rw [hD]; positivity
  have h0 : highDepthWeight 0=-((196+197*Real.sqrt 2)/256) := by norm_num [highDepthWeight,HighInterpolation.gainWeight,Fin.ext_iff] <;> ring
  have h1 : highDepthWeight 1=(12+7*Real.sqrt 2)/64 := by norm_num [highDepthWeight,HighInterpolation.gainWeight,Fin.ext_iff]
  have h2 : highDepthWeight 2=(17+3*Real.sqrt 2)/32 := by norm_num [highDepthWeight,HighInterpolation.gainWeight,Fin.ext_iff]
  have hs := Silver.sqrt_two_bounds
  rw [h0,h1,h2]
  constructor
  · have hh : (-((196+197*Real.sqrt 2)/256))/HighAffine.D.real ≥ (1/16:ℝ)-2 :=
      (le_div_iff₀ hDp).mpr (by rw [hD]; linarith only [hs.1,hs.2])
    linarith only [hh]
  constructor
  · have hh : (-((196+197*Real.sqrt 2)/256))/HighAffine.D.real ≤ (3:ℝ)-2 :=
      (div_le_iff₀ hDp).mpr (by rw [hD]; linarith only [hs.1,hs.2])
    linarith only [hh]
  constructor
  · have hh : ((12+7*Real.sqrt 2)/64)/HighAffine.D.real ≥ (1/16:ℝ)-1 :=
      (le_div_iff₀ hDp).mpr (by rw [hD]; linarith only [hs.1,hs.2])
    linarith only [hh]
  constructor
  · have hh : ((12+7*Real.sqrt 2)/64)/HighAffine.D.real ≤ (3:ℝ)-1 :=
      (div_le_iff₀ hDp).mpr (by rw [hD]; linarith only [hs.1,hs.2])
    linarith only [hh]
  constructor
  · apply (le_div_iff₀ hDp).mpr
    rw [hD]
    linarith only [hs.1,hs.2]
  · apply (div_le_iff₀ hDp).mpr
    rw [hD]
    linarith only [hs.1,hs.2]

theorem depthCoefficient_bounds (d j : ℕ) : (1/16:ℝ) ≤ depthCoefficient d j ∧ depthCoefficient d j ≤ 3 := by
  obtain ⟨h0l,h0u,h1l,h1u,h2l,h2u⟩ := high_depth_coefficient_bounds
  unfold depthCoefficient
  split_ifs
  · norm_num
  · exact ⟨h0l,h0u⟩
  · exact ⟨h1l,h1u⟩
  · exact ⟨h2l,h2u⟩

def scoreMass (d : ℕ) : ℝ := ∑ j ∈ Finset.range (d+3),(2:ℝ)^j*depthCoefficient d j

theorem sum_two_powers (n : ℕ) : (∑ j ∈ Finset.range n,(2:ℝ)^j)=(2:ℝ)^n-1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih,pow_succ]; ring

theorem scoreMass_bounds (d : ℕ) : (2:ℝ)^d/16 ≤ scoreMass d ∧ scoreMass d ≤ 24*(2:ℝ)^d := by
  have hsum : (2:ℝ)^d*depthCoefficient d d ≤ scoreMass d := Finset.single_le_sum
    (fun j hj => mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) j) (by linarith only [(depthCoefficient_bounds d j).1]))
    (by simp only [Finset.mem_range]; omega)
  have hlow := mul_le_mul_of_nonneg_left (depthCoefficient_bounds d d).1 (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) d)
  have hupper : scoreMass d ≤ 3*(∑ j ∈ Finset.range (d+3),(2:ℝ)^j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j hj => by
      have hh := mul_le_mul_of_nonneg_left (depthCoefficient_bounds d j).2 (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) j)
      nlinarith only [hh])
  rw [sum_two_powers,pow_add] at hupper
  norm_num only [pow_succ,pow_zero] at hupper
  constructor <;> nlinarith only [hsum,hlow,hupper]

theorem scoreMass_positive (d : ℕ) : 0<scoreMass d :=
  (div_pos (pow_pos (by norm_num : (0:ℝ)<2) d) (by norm_num)).trans_le (scoreMass_bounds d).1

theorem log_cube_le_tileDepth (u : ℝ) (hu : 1 ≤ Real.log u) : (Real.log u)^3 ≤ (2:ℝ)^tileDepth u := by
  have hlog : 0<Real.log u := by linarith
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hh := (div_le_iff₀ hlog2).mp (tileDepth_bounds u hu).1
  have he := Real.exp_le_exp.mpr hh
  have hl : Real.exp (3*Real.log (Real.log u))=(Real.log u)^3 := by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos hlog]
    congr 1
    ring
  have hr : Real.exp ((tileDepth u:ℝ)*Real.log 2)=(2:ℝ)^tileDepth u := by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    congr 1
    ring
  rwa [hl,hr] at he

theorem scoreMass_inverse_log_bound (u : ℝ) (hu : 1 ≤ Real.log u) :
    1/scoreMass (tileDepth u) ≤ 16/(Real.log u)^3 := by
  have hp := scoreMass_positive (tileDepth u)
  have hlog : 0<(Real.log u)^3 := pow_pos (by linarith) _
  apply (div_le_div_iff₀ hp hlog).mpr
  have hlow := (scoreMass_bounds (tileDepth u)).1
  have hcube := log_cube_le_tileDepth u hu
  nlinarith only [hlow,hcube]

end
end SilverAudit.Transport
