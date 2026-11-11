-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.TileClockParameters

namespace SilverAudit.Tiles
open Bands Shallow HighVariation HighParameters HighClockMap HighNeighborhood
noncomputable section
set_option maxHeartbeats 4000000

def actualParameters (T : ScheduleTree) (v : List Bool) (s : ℝ) : Param :=
  parametersFromTree (clockMass T v) (clockPivot T v) s

/-- Every mass in the high interpolation system is precisely the
corresponding original signed interval mass divided by the common scale. -/
theorem massOf_actualParameters (T : ScheduleTree) (v : List Bool) (s B Λ η : ℝ)
    (hs : 0<s) (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1)
    (hgood : ∀ a : List Bool,a.length ≤ 2 → T.IsGood (v++a) B Λ η) (i : Fin 15) :
    massOf (actualParameters T v s) i=clockMass T v i/s :=
  massOf_parametersFromTree _ _ s (clockMass_positive T v 4).ne'
    (clockPivot_positive T v B Λ η hB hΛ hη hgood 0).ne' hs.ne'
    (clockMass_conservation T v B Λ η hB hΛ hη hgood) i

theorem pivotOf_actualParameters (T : ScheduleTree) (v : List Bool) (s B Λ η : ℝ)
    (hs : 0<s) (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1)
    (hgood : ∀ a : List Bool,a.length ≤ 2 → T.IsGood (v++a) B Λ η) (i : Fin 7) :
    pivotOf (actualParameters T v s) i=clockPivot T v i/s :=
  pivotOf_parametersFromTree _ _ s (clockMass_positive T v 4).ne'
    (clockPivot_positive T v B Λ η hB hΛ hη hgood 0).ne' hs.ne' i

theorem actualParameters_positive (T : ScheduleTree) (v : List Bool) (s B Λ η : ℝ)
    (hs : 0<s) (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1)
    (hgood : ∀ a : List Bool,a.length ≤ 2 → T.IsGood (v++a) B Λ η) :
    ParametersPositive (actualParameters T v s) :=
  parametersFromTree_positive _ _ s (clockMass_positive T v)
    (clockPivot_positive T v B Λ η hB hΛ hη hgood) hs
    (clockMass_conservation T v B Λ η hB hΛ hη hgood)

theorem gainOf_actualParameters (T : ScheduleTree) (v : List Bool) (s B Λ η : ℝ)
    (hs : 0<s) (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1) (hv : v.all id=false)
    (hgood : ∀ a : List Bool,a.length ≤ 2 → T.IsGood (v++a) B Λ η) (i : Fin 7) :
    gainOf (actualParameters T v s) i=T.effectiveGain (v++treeWords (parentNode i)) Λ := by
  unfold actualParameters
  rw [gainOf_parametersFromTree (clockMass T v) (clockPivot T v) s (clockMass_positive T v)
    (clockPivot_positive T v B Λ η hB hΛ hη hgood) hs
    (clockMass_conservation T v B Λ η hB hΛ hη hgood)]
  exact clockGain_actual T v Λ hv i

theorem gap_actualParameters (T : ScheduleTree) (v : List Bool) (s B Λ η : ℝ)
    (hs : 0<s) (hB : 2 ≤ B) (hΛ : 0 ≤ Λ) (hη : η<1)
    (hgood : ∀ a : List Bool,a.length ≤ 2 → T.IsGood (v++a) B Λ η) (i : Fin 8) :
    gap (actualParameters T v s) i=T.intervalMass (v++tileBits i)/s := by
  rw [← massOf_leaf,massOf_actualParameters T v s B Λ η hs hB hΛ hη hgood]
  unfold clockMass
  rw [treeWords_leaf]

theorem sourceHeight_actualParameters (T : ScheduleTree) (v : List Bool) (s : ℝ) :
    H1 (actualParameters T v s)=(clockMass T v 3+clockPivot T v 1)/s ∧
      H2 (actualParameters T v s)=(clockMass T v 5+clockPivot T v 2)/s := by
  constructor
  · change clockMass T v 3/s+clockPivot T v 1/s=_
    ring
  · change clockMass T v 5/s+clockPivot T v 2/s=_
    ring

theorem actualParameters_inverse_scale (T : ScheduleTree) (v : List Bool) (s : ℝ) :
    actualParameters T v s 15=1/s := rfl

theorem terminal_pivot_actualParameters (T : ScheduleTree) (v : List Bool) (s Ke : ℝ)
    (hs : 0<s) (hKe : 0<Ke) :
    actualParameters T v s 5/(clockMass T v 6/Ke)=Ke/s := by
  change (clockMass T v 6/s)/(clockMass T v 6/Ke)=Ke/s
  field_simp [(clockMass_positive T v 6).ne',hKe.ne',hs.ne']
  <;> ring

end
end SilverAudit.Tiles
