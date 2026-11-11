-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TileExteriorPivots

namespace SilverAudit.Tiles
open Bands
noncomputable section
set_option maxHeartbeats 5200000

/-- The literal coefficients alpha_j in the complete-tile score. -/
def depthCoefficient (d j : ℕ) : ℝ :=
  if j<d then 2 else if j=d then 2+highDepthWeight 0/HighAffine.D.real
  else if j=d+1 then 1+highDepthWeight 1/HighAffine.D.real else highDepthWeight 2/HighAffine.D.real

theorem depthCoefficient_at (d : ℕ) :
    depthCoefficient d d=2+highDepthWeight 0/HighAffine.D.real ∧
    depthCoefficient d (d+1)=1+highDepthWeight 1/HighAffine.D.real ∧
    depthCoefficient d (d+2)=highDepthWeight 2/HighAffine.D.real := by
  simp [depthCoefficient,show ¬d+1<d by omega,show d+1 ≠ d by omega,
    show ¬d+2<d by omega,show d+2 ≠ d by omega,show d+2 ≠ d+1 by omega]

theorem depthCoefficient_sum (d : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range (d+3),depthCoefficient d j*f j)=
      2*(∑ j ∈ Finset.range (d+1),f j)+f (d+1)+
        ∑ j ∈ Finset.range 3,highDepthWeight j/HighAffine.D.real*f (d+j) := by
  have hfront : (∑ j ∈ Finset.range d,depthCoefficient d j*f j)=2*(∑ j ∈ Finset.range d,f j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [depthCoefficient,if_pos (Finset.mem_range.mp hj)]
  obtain ⟨h0,h1,h2⟩ := depthCoefficient_at d
  rw [Finset.sum_range_add,hfront]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.add_zero,h0,h1,h2]
  ring

def completeScore (T : ScheduleTree) (v : List Bool) (d : ℕ) (Λ cstar : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (d+3),depthCoefficient d j*(∑ b ∈ levelWords j,T.effectiveGain (v++b) Λ))+
    cstar*(∑ j ∈ Finset.range 3,∑ b ∈ levelWords (d+j),|T.effectiveGain (v++b) Λ|)

/-- The literal source alpha_j score is exactly the complete pair-product
gain sum plus all actual high-group scores, with no lost gain term. -/
theorem completeScore_decomposition (T : ScheduleTree) (v : List Bool) (d : ℕ) (Λ cstar : ℝ) :
    completeScore T v d Λ cstar=
      2*(∑ a ∈ prefixWords d,T.effectiveGain (v++a) Λ)+
      (∑ a ∈ levelWords (d+1),T.effectiveGain (v++a) Λ)+
      ∑ a ∈ levelWords d,tileScore T (v++a) Λ cstar := by
  unfold completeScore
  rw [depthCoefficient_sum,complete_tileScore_sum,sum_prefixWords]
  ring

end
end SilverAudit.Tiles
