-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ShallowPlaneGeometry

namespace SilverAudit.Shallow
noncomputable section
set_option maxHeartbeats 3200000

def firstValue (B N a H C v : ℝ) : ℝ := (v*B-(1-v)*a^2*N)/H-C
def secondValue (N a u v : ℝ) : ℝ := ((1-v)*a^2*N)/u

theorem plane_difference_start (t k u H B N a C : ℝ)
    (hH : H=t+k) (hH0 : H ≠ 0) (hk : k ≠ 0) (hu : u ≠ 0) :
    firstValue B N a H C (k/H)-secondValue N a u (k/H)=
      (k/H^2)*(B-a^2*(t*(H+u)/(k*u))*N-(H^2/k)*C) := by
  have htk : t+k ≠ 0 := hH ▸ hH0
  rw [hH]
  unfold firstValue secondValue
  field_simp
  <;> ring

theorem plane_height_start (t k H B N a C : ℝ)
    (hH : H=t+k) (hH0 : H ≠ 0) (hk : k ≠ 0) :
    firstValue B N a H C (k/H)-3*(k/H)*B/(7*H)=
      (k/H^2)*((4/7)*B-(t/k)*a^2*N-(H^2/k)*C) := by
  have htk : t+k ≠ 0 := hH ▸ hH0
  rw [hH]
  unfold firstValue
  field_simp
  <;> ring

theorem first_planes_domination (t k u H B N a C v : ℝ)
    (ht : 0<t) (hk : 0<k) (hu : 0<u) (hH : H=t+k)
    (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hnorm : a^2*(t*(H+u)/(k*u))*N+(H^2/k)*C ≤ B)
    (hheight : (7/4)*((t/k)*a^2*N+(H^2/k)*C) ≤ B)
    (hv : k/H ≤ v) :
    secondValue N a u v ≤ firstValue B N a H C v ∧
      3*v*B/(7*H) ≤ firstValue B N a H C v ∧ 0 ≤ firstValue B N a H C v := by
  have hHpos : 0<H := by linarith
  have hfactor : 0 ≤ k/H^2 := div_nonneg hk.le (sq_nonneg H)
  have hNaa : 0 ≤ a^2*N := mul_nonneg (sq_nonneg a) hN
  have hdiff0 : 0 ≤ firstValue B N a H C (k/H)-secondValue N a u (k/H) := by
    rw [plane_difference_start t k u H B N a C hH hHpos.ne' hk.ne' hu.ne']
    exact mul_nonneg hfactor (by linarith only [hnorm])
  have hdiff : firstValue B N a H C v-secondValue N a u v=
      firstValue B N a H C (k/H)-secondValue N a u (k/H)+
        (v-k/H)*(B/H+a^2*N/H+a^2*N/u) := by unfold firstValue secondValue; ring
  have hslope : 0 ≤ B/H+a^2*N/H+a^2*N/u := by positivity
  have hheight0 : 0 ≤ firstValue B N a H C (k/H)-3*(k/H)*B/(7*H) := by
    rw [plane_height_start t k H B N a C hH hHpos.ne' hk.ne']
    exact mul_nonneg hfactor (by linarith only [hheight])
  have hheightEq : firstValue B N a H C v-3*v*B/(7*H)=
      firstValue B N a H C (k/H)-3*(k/H)*B/(7*H)+
        (v-k/H)*((4/7)*B/H+a^2*N/H) := by unfold firstValue; ring
  have hslope2 : 0 ≤ (4/7)*B/H+a^2*N/H := by positivity
  have hdom := mul_nonneg (sub_nonneg.mpr hv) hslope
  have hhigh := mul_nonneg (sub_nonneg.mpr hv) hslope2
  have hv0 : 0 ≤ v := (div_nonneg hk.le hHpos.le).trans hv
  have hlow : 0 ≤ 3*v*B/(7*H) := by positivity
  constructor
  · linarith only [hdiff0,hdiff,hdom]
  constructor <;> linarith only [hheight0,hheightEq,hhigh,hlow]

theorem firstValue_after_one (B N a H C v : ℝ) (hB : 0 ≤ B) (hN : 0 ≤ N) (hH : 0<H) (hv : 1 ≤ v) :
    B/H-C ≤ firstValue B N a H C v := by
  have heq : firstValue B N a H C v-(B/H-C)=(v-1)*(B+a^2*N)/H := by unfold firstValue; ring
  have hh : 0 ≤ (v-1)*(B+a^2*N)/H := by positivity
  linarith only [heq,hh]

end
end SilverAudit.Shallow
