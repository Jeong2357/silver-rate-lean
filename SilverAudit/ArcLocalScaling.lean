-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ArcSupportedTrace

namespace SilverAudit.Arc
open Set
noncomputable section

def localShift (D : ℝ) (R : Plane) : Plane := vec (1-R 0/D) (R 1/D)

theorem initial_cost_positive (ε : ℝ) (hε : 0 < ε) (R : Plane)
    (hR0 : 0 ≤ R 0) (hR1 : 0 ≤ R 1) (hne : R ≠ 0) : 0 < R 0+R 1/ε := by
  by_contra h
  have hquot : 0 ≤ R 1/ε := div_nonneg hR1 hε.le
  have hz0 : R 0=0 := by linarith
  have hz1 : R 1=0 := by
    have hh : R 1/ε=0 := by linarith
    exact (div_eq_zero_iff).mp hh |>.resolve_right hε.ne'
  apply hne
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases i <;> assumption

theorem localShift_start (D : ℝ) (hD : D ≠ 0) (R : Plane) :
    localShift D R+D⁻¹ • reflect R=vec 1 0 := by
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases i
  · change (1-R 0/D)+D⁻¹*R 0=1
    field_simp <;> ring
  · change R 1/D+D⁻¹*(-R 1)=0
    ring

theorem localShift_fits (ε D : ℝ) (hε : 0 < ε) (hD : 0 < D) (R : Plane)
    (hR1 : 0 ≤ R 1) (hcost : R 0+R 1/ε ≤ D) :
    0 ≤ (localShift D R) 1 ∧ (localShift D R) 1 ≤ ε*(localShift D R) 0 ∧ 0 ≤ (localShift D R) 0 := by
  have hz1 : 0 ≤ (localShift D R) 1 := div_nonneg hR1 hD.le
  have hc := mul_le_mul_of_nonneg_left hcost hε.le
  have he : ε*(R 0+R 1/ε)=ε*R 0+R 1 := by field_simp <;> ring
  rw [he] at hc
  have hfit : (localShift D R) 1 ≤ ε*(localShift D R) 0 := by
    change R 1/D ≤ ε*(1-R 0/D)
    apply (div_le_iff₀ hD).mpr
    have hh : ε*(1-R 0/D)*D=ε*D-ε*R 0 := by field_simp <;> ring
    rw [hh]
    linarith
  refine ⟨hz1,hfit,?_⟩
  nlinarith

theorem localShift_special (ε b D W : ℝ) (hD : 0 < D) (R : Plane)
    (hden : D=R 0+(b-1)*ε) (hsize : W ≤ (b-1)*ε^2) :
    (localShift D R) 0=(b-1)*ε/D ∧ D⁻¹*W ≤ ε*(localShift D R) 0 := by
  have he : (localShift D R) 0=(b-1)*ε/D := by
    change 1-R 0/D=(b-1)*ε/D
    apply (eq_div_iff hD.ne').mpr
    have hh : (1-R 0/D)*D=D-R 0 := by field_simp
    rw [hh,hden]
    ring
  refine ⟨he,?_⟩
  rw [he]
  have hh := div_le_div_of_nonneg_right hsize hD.le
  calc
    D⁻¹*W=W/D := by ring
    _ ≤ (b-1)*ε^2/D := hh
    _ = ε*((b-1)*ε/D) := by ring

end
end SilverAudit.Arc
