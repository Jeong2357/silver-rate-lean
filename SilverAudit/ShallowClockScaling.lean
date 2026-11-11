-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ShallowNegativeMass

namespace SilverAudit.Shallow
open Bands
noncomputable section
set_option maxHeartbeats 3800000

def rescaleClocks (θ : ClockParam) (s : ℝ) : ClockParam := fun i => s*θ i

theorem clock_functions_rescale (θ : ClockParam) (s : ℝ) (hs : 0<s) (hp : ∀ i,0<θ i) :
    clockHeight (rescaleClocks θ s)=s*clockHeight θ ∧
      clockRatio (rescaleClocks θ s)=clockRatio θ ∧ clockD (rescaleClocks θ s)=clockD θ ∧
      normOffsetRatio (rescaleClocks θ s)=normOffsetRatio θ ∧
      normHeightRatio (rescaleClocks θ s)=normHeightRatio θ ∧
      normSlopeRatio (rescaleClocks θ s)=normSlopeRatio θ := by
  have h1 := (hp 1).ne'
  have h2 := (hp 2).ne'
  have h3 := (hp 3).ne'
  have hH : 0<clockHeight θ := add_pos (hp 0) (hp 1)
  have ha : 0<clockRatio θ := div_pos (hp 2) (hp 3)
  have hD : 0<clockD θ := div_pos (mul_pos (hp 0) (add_pos hH (hp 2))) (mul_pos (hp 1) (hp 2))
  have hHs : clockHeight (rescaleClocks θ s)=s*clockHeight θ := by unfold clockHeight rescaleClocks; ring
  have has : clockRatio (rescaleClocks θ s)=clockRatio θ := by
    unfold clockRatio rescaleClocks
    field_simp
    <;> ring
  have hDs : clockD (rescaleClocks θ s)=clockD θ := by
    unfold clockD
    rw [hHs]
    dsimp only [rescaleClocks]
    field_simp
    <;> ring
  refine ⟨hHs,has,hDs,?_,?_,?_⟩
  · unfold normOffsetRatio
    rw [hHs,has,hDs]
    dsimp only [rescaleClocks]
    field_simp
    <;> ring
  · unfold normHeightRatio
    rw [hDs]
    dsimp only [rescaleClocks]
    field_simp
    <;> ring
  · unfold normSlopeRatio
    rw [has,hDs]

theorem clock_conditions_rescale (θ : ClockParam) (s K σ : ℝ) (hs : 0<s) (hp : ClockConditions θ K σ) :
    ClockConditions (rescaleClocks θ s) K σ := by
  obtain ⟨hpos,hH,ha,hD,hr0,hrK,ht0,htK,htσ,hz0,hzK,hcoeff⟩ := hp
  obtain ⟨hHs,has,hDs,hrs,hts,hzs⟩ := clock_functions_rescale θ s hs hpos
  refine ⟨fun i => mul_pos hs (hpos i),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hHs]; exact mul_pos hs hH
  · rwa [has]
  · rwa [hDs]
  · rwa [hrs]
  · rwa [hrs]
  · rwa [hts]
  · rwa [hts]
  · rwa [hts]
  · rwa [hzs]
  · rwa [hzs]
  · intro e he heq
    rw [has,hHs]
    change clockRatio θ*(1+e)*(s*θ 4) ≤ s*clockHeight θ
    have hh := mul_le_mul_of_nonneg_left (hcoeff e he heq) hs.le
    nlinarith only [hh]

def physicalClocks (T : ScheduleTree) (p : List Bool) : ClockParam :=
  ![T.intervalMass ((p++[false])++[false]),T.virtualPivot (p++[false]),
    T.intervalMass ((p++[false])++[true]),T.virtualPivot p,
    T.intervalMass ((p++[true])++[false]),T.intervalMass p]

theorem actualClocks_eq_normalized (T : ScheduleTree) (p : List Bool) (B : ℝ) :
    actualClocks T p B=fun i => physicalClocks T p i/(T.vertexValue p-B) := by
  ext i
  fin_cases i <;> rfl

theorem physicalClocks_eq_rescale (T : ScheduleTree) (p : List Bool) (B : ℝ) (ht : T.vertexValue p-B ≠ 0) :
    physicalClocks T p=rescaleClocks (actualClocks T p B) (T.vertexValue p-B) := by
  rw [actualClocks_eq_normalized]
  ext i
  change physicalClocks T p i=(T.vertexValue p-B)*(physicalClocks T p i/(T.vertexValue p-B))
  field_simp
  <;> ring

theorem physical_clock_conditions (T : ScheduleTree) (p : List Bool) (B K σ : ℝ)
    (ht : B<T.vertexValue p) (hp : ClockConditions (actualClocks T p B) K σ) :
    ClockConditions (physicalClocks T p) K σ := by
  rw [physicalClocks_eq_rescale T p B (sub_pos.mpr ht).ne']
  exact clock_conditions_rescale _ _ K σ (sub_pos.mpr ht) hp

end
end SilverAudit.Shallow
