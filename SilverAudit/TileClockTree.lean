-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.ActualTileGains
import SilverAudit.HighLemma

namespace SilverAudit.Tiles
open Bands Shallow HighVariation
noncomputable section
set_option maxHeartbeats 4000000

def treeWords : Fin 15 → List Bool :=
  ![[],[false],[true],[false,false],[false,true],[true,false],[true,true],
    [false,false,false],[false,false,true],[false,true,false],[false,true,true],
    [true,false,false],[true,false,true],[true,true,false],[true,true,true]]

theorem treeWords_left : ∀ i : Fin 7,treeWords (childL i)=treeWords (parentNode i)++[false] := by decide +kernel
theorem treeWords_right : ∀ i : Fin 7,treeWords (childR i)=treeWords (parentNode i)++[true] := by decide +kernel
theorem treeWords_parent_length : ∀ i : Fin 7,(treeWords (parentNode i)).length ≤ 2 := by decide +kernel
theorem treeWords_leaf : ∀ i : Fin 8,treeWords (gapNode i)=tileBits i := by decide +kernel

theorem tileTargets_chronological (v : List Bool) (i : Fin 7) :
    tileTargets v (HighClockMap.chronological i).castSucc=some (v++treeWords (parentNode i)) := by
  fin_cases i <;> first | rfl | exact congrArg some (List.append_nil v).symm

def clockMass (T : ScheduleTree) (v : List Bool) (i : Fin 15) : ℝ := T.intervalMass (v++treeWords i)
def clockPivot (T : ScheduleTree) (v : List Bool) (i : Fin 7) : ℝ := T.virtualPivot (v++treeWords (parentNode i))

theorem clockMass_positive (T : ScheduleTree) (v : List Bool) (i : Fin 15) : 0<clockMass T v i :=
  intervalMass_positive T _

theorem clockPivot_positive (T : ScheduleTree) (v : List Bool) (B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1)
    (hgood : ∀ a : List Bool,a.length ≤ 2 → T.IsGood (v++a) B Λ η) (i : Fin 7) : 0<clockPivot T v i :=
  (T.record_virtual_split (v++treeWords (parentNode i)) B Λ η hB hΛ hη
    (hgood _ (treeWords_parent_length i))).1

/-- The fifteen literal signed interval masses and seven actual virtual
pivots satisfy the complete depth-three conservation equations. -/
theorem clockMass_conservation (T : ScheduleTree) (v : List Bool) (B Λ η : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1)
    (hgood : ∀ a : List Bool,a.length ≤ 2 → T.IsGood (v++a) B Λ η) (i : Fin 7) :
    clockMass T v (childL i)+clockMass T v (childR i)+clockPivot T v i=clockMass T v (parentNode i) := by
  have hh := (T.record_virtual_split (v++treeWords (parentNode i)) B Λ η hB hΛ hη
    (hgood _ (treeWords_parent_length i))).2.1
  unfold clockMass clockPivot
  rw [treeWords_left,treeWords_right]
  simp only [List.append_assoc] at hh ⊢
  linarith only [hh]

theorem clockGain_actual (T : ScheduleTree) (v : List Bool) (Λ : ℝ) (hv : v.all id=false) (i : Fin 7) :
    Real.log (clockPivot T v i*clockMass T v (parentNode i)/
      (clockMass T v (childL i)*clockMass T v (childR i)))=
        T.effectiveGain (v++treeWords (parentNode i)) Λ := by
  rw [T.effectiveGain_eq_virtual _ Λ (terminalPadding_descendant v _ Λ hv)]
  unfold clockMass clockPivot Silver.gain
  rw [treeWords_left,treeWords_right]
  simp only [List.append_assoc]

end
end SilverAudit.Tiles
