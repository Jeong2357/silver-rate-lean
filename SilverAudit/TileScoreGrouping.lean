-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TileNormFactors

namespace SilverAudit.Tiles
open Bands HighInterpolation HighVariation
noncomputable section
set_option maxHeartbeats 5200000

theorem sum_level_one {α : Type*} [AddCommMonoid α] (f : List Bool → α) :
    (∑ a ∈ levelWords 1,f a)=f [false]+f [true] := by
  simpa only [levelWords_zero,Finset.sum_singleton] using sum_level_first_bit 0 f

theorem sum_level_two {α : Type*} [AddCommMonoid α] (f : List Bool → α) :
    (∑ a ∈ levelWords 2,f a)=(f [false,false]+f [false,true])+(f [true,false]+f [true,true]) := by
  rw [sum_level_first_bit,sum_level_one,sum_level_one]

/-- The seven BFS gain coordinates enumerate all selected vertices at
depths zero, one and two exactly once. -/
theorem sum_treeWords_levels {α : Type*} [AddCommMonoid α] (f : List Bool → α) :
    (∑ i : Fin 7,f (treeWords (parentNode i)))=
      ∑ j ∈ Finset.range 3,∑ a ∈ levelWords j,f a := by
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,levelWords_zero,Finset.sum_singleton]
  rw [sum_level_one,sum_level_two]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change f []+(f [false]+(f [true]+(f [false,false]+(f [false,true]+(f [true,false]+f [true,true])))))=
    (f []+(f [false]+f [true]))+((f [false,false]+f [false,true])+(f [true,false]+f [true,true]))
  ac_rfl

def highDepthWeight (j : ℕ) : ℝ := if j=0 then gainWeight 0 else if j=1 then gainWeight 1 else gainWeight 3

theorem gainWeight_depth (i : Fin 7) : gainWeight i=highDepthWeight (treeWords (parentNode i)).length := by
  fin_cases i <;> rfl

theorem sum_high_weights_levels (f : List Bool → ℝ) :
    (∑ i : Fin 7,gainWeight i/HighAffine.D.real*f (treeWords (parentNode i)))=
      ∑ j ∈ Finset.range 3,highDepthWeight j/HighAffine.D.real*(∑ a ∈ levelWords j,f a) := by
  classical
  simp_rw [gainWeight_depth]
  rw [sum_treeWords_levels (fun a => highDepthWeight a.length/HighAffine.D.real*f a)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [(mem_levelWords a j).mp ha]

theorem tileScore_by_depth (T : ScheduleTree) (v : List Bool) (Λ cstar : ℝ) :
    tileScore T v Λ cstar=
      (∑ j ∈ Finset.range 3,highDepthWeight j/HighAffine.D.real*
        (∑ a ∈ levelWords j,T.effectiveGain (v++a) Λ))+
      cstar*(∑ j ∈ Finset.range 3,∑ a ∈ levelWords j,|T.effectiveGain (v++a) Λ|) := by
  unfold tileScore
  rw [sum_high_weights_levels (fun a => T.effectiveGain (v++a) Λ),
    sum_treeWords_levels (fun a => |T.effectiveGain (v++a) Λ|)]

/-- Every deep gain and its absolute value occurs in one unique
depth-d tile group; the exact high-lemma weights remain unchanged. -/
theorem complete_tileScore_sum (T : ScheduleTree) (v : List Bool) (d : ℕ) (Λ cstar : ℝ) :
    (∑ a ∈ levelWords d,tileScore T (v++a) Λ cstar)=
      (∑ j ∈ Finset.range 3,highDepthWeight j/HighAffine.D.real*
        (∑ b ∈ levelWords (d+j),T.effectiveGain (v++b) Λ))+
      cstar*(∑ j ∈ Finset.range 3,∑ b ∈ levelWords (d+j),|T.effectiveGain (v++b) Λ|) := by
  classical
  simp_rw [tileScore_by_depth]
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← Finset.mul_sum]
    congr 1
    simpa only [List.append_assoc] using
      (sum_levelWords_add d j (fun b => T.effectiveGain (v++b) Λ)).symm
  · congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    simpa only [List.append_assoc] using
      (sum_levelWords_add d j (fun b => |T.effectiveGain (v++b) Λ|)).symm

end
end SilverAudit.Tiles
