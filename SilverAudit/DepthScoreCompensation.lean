-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ScoreCompensation
import SilverAudit.DescendantScoreReindex

namespace SilverAudit.Transport
open Bands Tiles
noncomputable section
set_option maxHeartbeats 10000000

theorem depth_coefficient_error (d : ℕ) (γ : ℕ → ℝ) (E w H t rem : ℝ)
    (hPrec : ∀ j : ℕ,j ≤ d+2 → |γ j-(2:ℝ)^j*w*H| ≤ E*(2:ℝ)^j*w*(t*H+rem)) :
    |(∑ j ∈ Finset.range (d+3),depthCoefficient d j*γ j)-scoreMass d*w*H| ≤
      E*scoreMass d*w*(t*H+rem) := by
  have hcoeff (j : ℕ) : 0 ≤ depthCoefficient d j := by linarith only [(depthCoefficient_bounds d j).1]
  have heq : (∑ j ∈ Finset.range (d+3),depthCoefficient d j*γ j)-scoreMass d*w*H=
      ∑ j ∈ Finset.range (d+3),depthCoefficient d j*(γ j-(2:ℝ)^j*w*H) := by
    simp_rw [mul_sub,Finset.sum_sub_distrib]
    congr 1
    unfold scoreMass
    rw [Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [heq]
  calc
    _ ≤ ∑ j ∈ Finset.range (d+3),|depthCoefficient d j*(γ j-(2:ℝ)^j*w*H)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.range (d+3),depthCoefficient d j*|γ j-(2:ℝ)^j*w*H| := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [abs_mul,abs_of_nonneg (hcoeff j)]
    _ ≤ ∑ j ∈ Finset.range (d+3),depthCoefficient d j*(E*(2:ℝ)^j*w*(t*H+rem)) :=
      Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hPrec j (by have hh := Finset.mem_range.mp hj; omega)) (hcoeff j))
    _ = ∑ j ∈ Finset.range (d+3),((2:ℝ)^j*depthCoefficient d j)*(E*w*(t*H+rem)) := by
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = scoreMass d*(E*w*(t*H+rem)) := (Finset.sum_mul _ _ _).symm
    _ = E*scoreMass d*w*(t*H+rem) := by ring

/-- The high-tile absolute-gain bonus pays every signed coefficient error.
Only the explicit endpoint-remainder loss survives. -/
theorem depth_score_compensation (d : ℕ) (γ : ℕ → ℝ) (E w H t rem cstar G : ℝ)
    (hγ : ∀ j : ℕ,j ≤ d+2 → 0 ≤ γ j) (hE : 0 ≤ E) (hw : 0 ≤ w) (hH : 0 ≤ H)
    (ht : 0 ≤ t) (hr : 0 ≤ rem) (hc : 0 ≤ cstar)
    (hsmall : E*(cstar+24)*t ≤ cstar)
    (hPrec : ∀ j : ℕ,j ≤ d+2 → |γ j-(2:ℝ)^j*w*H| ≤ E*(2:ℝ)^j*w*(t*H+rem)) :
    scoreMass d*w*H*G-E*(1+16*cstar)*scoreMass d*rem*w*|G| ≤
      (∑ j ∈ Finset.range (d+3),depthCoefficient d j*γ j)*G+
        cstar*(∑ j ∈ Finset.range 3,γ (d+j))*|G| := by
  have hA := depth_coefficient_error d γ E w H t rem hPrec
  have hTail : γ d ≤ ∑ j ∈ Finset.range 3,γ (d+j) := by
    have hh := Finset.single_le_sum (s := Finset.range 3) (f := fun j => γ (d+j))
      (fun j hj => hγ (d+j) (by have hh := Finset.mem_range.mp hj; omega)) (by norm_num : 0 ∈ Finset.range 3)
    simpa only [Nat.add_zero] using hh
  have hHead := (abs_le.mp (hPrec d (by omega))).1
  have hTailScale := mul_le_mul_of_nonneg_left hTail hc
  have hHeadScale := mul_le_mul_of_nonneg_left hHead hc
  have hBoost : cstar*(2:ℝ)^d*w*H-cstar*E*(2:ℝ)^d*w*(t*H+rem) ≤
      cstar*(∑ j ∈ Finset.range 3,γ (d+j)) := by nlinarith only [hTailScale,hHeadScale]
  have hP : (2:ℝ)^d ≤ 16*scoreMass d := by have hh := (scoreMass_bounds d).1; linarith only [hh]
  exact scalar_score_compensation _ _ (scoreMass d) ((2:ℝ)^d) w H t rem E cstar G hw hH ht hr hE hc
    (scoreMass_bounds d).2 hP hsmall hA hBoost (pow_nonneg (by norm_num) _)

end
end SilverAudit.Transport
