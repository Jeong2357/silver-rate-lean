-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighClocks
import SilverAudit.HighCurveData
import SilverAudit.HighVariation

namespace SilverAudit.HighVariation
open SilverAudit.High SilverAudit.HighAffine Q2
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0

theorem massPath_realizes (a : Fin 16) (i : Fin 15) :
    Jet.Realizes (massPath a i) (massJet a i) :=
  ⟨massPath_zero a i, massPath_hasDerivAt a i⟩

theorem pivotPath_realizes (a : Fin 16) (i : Fin 7) :
    Jet.Realizes (pivotPath a i) (pivotJet a i) :=
  ⟨pivotPath_zero a i, pivotPath_hasDerivAt a i⟩

def gradPath (a : Fin 16) (i j : Fin 8) (t : ℝ) : ℝ :=
  if i = 7 then (grad i j).real / massPath a 6 t else (grad i j).real

theorem gradPath_realizes (a : Fin 16) (i j : Fin 8) :
    Jet.Realizes (gradPath a i j) (gradJet a i j) := by
  rw [gradient_jet_formula]
  unfold gradPath
  by_cases hi : i = 7
  · simp only [if_pos hi]
    exact Jet.div_sound (Jet.constant _) (massPath_realizes a 6) (gradient_denominator a)
  · simp only [if_neg hi]
    exact Jet.constant (grad i j)

def tauPath (a : Fin 16) (i : Fin 7) (t : ℝ) : ℝ :=
  massPath a (gapNode i.castSucc) t + pivotPath a (pivotOrder i) t

theorem tauPath_realizes (a : Fin 16) (i : Fin 7) :
    Jet.Realizes (tauPath a i) (tauJet a i) :=
  Jet.add_sound (massPath_realizes a _) (pivotPath_realizes a _)

def positionPath7 (a : Fin 16) (j : Fin 8) (t : ℝ) : ℝ :=
  massPath a 14 t * gradPath a 7 j t

theorem positionPath7_realizes (a : Fin 16) (j : Fin 8) :
    Jet.Realizes (positionPath7 a j) (positionJet a 7 j) := by
  rw [position_jet_last]
  exact Jet.mul_sound (massPath_realizes a 14) (gradPath_realizes a 7 j)

def positionPath6 (a : Fin 16) (j : Fin 8) (t : ℝ) : ℝ :=
  positionPath7 a j t + tauPath a 6 t * gradPath a 6 j t

theorem positionPath6_realizes (a : Fin 16) (j : Fin 8) :
    Jet.Realizes (positionPath6 a j) (positionJet a 6 j) := by
  have he : positionJet a 6 j = Jet.add (positionJet a 7 j)
    (Jet.mul (tauJet a 6) (gradJet a 6 j)) := position_jet_step a 6 j
  rw [he]
  exact Jet.add_sound (positionPath7_realizes a j)
    (Jet.mul_sound (tauPath_realizes a 6) (gradPath_realizes a 6 j))

def positionPath5 (a : Fin 16) (j : Fin 8) (t : ℝ) : ℝ :=
  positionPath6 a j t + tauPath a 5 t * gradPath a 5 j t

theorem positionPath5_realizes (a : Fin 16) (j : Fin 8) :
    Jet.Realizes (positionPath5 a j) (positionJet a 5 j) := by
  have he : positionJet a 5 j = Jet.add (positionJet a 6 j)
    (Jet.mul (tauJet a 5) (gradJet a 5 j)) := position_jet_step a 5 j
  rw [he]
  exact Jet.add_sound (positionPath6_realizes a j)
    (Jet.mul_sound (tauPath_realizes a 5) (gradPath_realizes a 5 j))

def positionPath4 (a : Fin 16) (j : Fin 8) (t : ℝ) : ℝ :=
  positionPath5 a j t + tauPath a 4 t * gradPath a 4 j t

theorem positionPath4_realizes (a : Fin 16) (j : Fin 8) :
    Jet.Realizes (positionPath4 a j) (positionJet a 4 j) := by
  have he : positionJet a 4 j = Jet.add (positionJet a 5 j)
    (Jet.mul (tauJet a 4) (gradJet a 4 j)) := position_jet_step a 4 j
  rw [he]
  exact Jet.add_sound (positionPath5_realizes a j)
    (Jet.mul_sound (tauPath_realizes a 4) (gradPath_realizes a 4 j))

def positionPath3 (a : Fin 16) (j : Fin 8) (t : ℝ) : ℝ :=
  positionPath4 a j t + tauPath a 3 t * gradPath a 3 j t

theorem positionPath3_realizes (a : Fin 16) (j : Fin 8) :
    Jet.Realizes (positionPath3 a j) (positionJet a 3 j) := by
  have he : positionJet a 3 j = Jet.add (positionJet a 4 j)
    (Jet.mul (tauJet a 3) (gradJet a 3 j)) := position_jet_step a 3 j
  rw [he]
  exact Jet.add_sound (positionPath4_realizes a j)
    (Jet.mul_sound (tauPath_realizes a 3) (gradPath_realizes a 3 j))

def positionPath2 (a : Fin 16) (j : Fin 8) (t : ℝ) : ℝ :=
  positionPath3 a j t + tauPath a 2 t * gradPath a 2 j t

theorem positionPath2_realizes (a : Fin 16) (j : Fin 8) :
    Jet.Realizes (positionPath2 a j) (positionJet a 2 j) := by
  have he : positionJet a 2 j = Jet.add (positionJet a 3 j)
    (Jet.mul (tauJet a 2) (gradJet a 2 j)) := position_jet_step a 2 j
  rw [he]
  exact Jet.add_sound (positionPath3_realizes a j)
    (Jet.mul_sound (tauPath_realizes a 2) (gradPath_realizes a 2 j))

def positionPath1 (a : Fin 16) (j : Fin 8) (t : ℝ) : ℝ :=
  positionPath2 a j t + tauPath a 1 t * gradPath a 1 j t

theorem positionPath1_realizes (a : Fin 16) (j : Fin 8) :
    Jet.Realizes (positionPath1 a j) (positionJet a 1 j) := by
  have he : positionJet a 1 j = Jet.add (positionJet a 2 j)
    (Jet.mul (tauJet a 1) (gradJet a 1 j)) := position_jet_step a 1 j
  rw [he]
  exact Jet.add_sound (positionPath2_realizes a j)
    (Jet.mul_sound (tauPath_realizes a 1) (gradPath_realizes a 1 j))

def positionPath0 (a : Fin 16) (j : Fin 8) (t : ℝ) : ℝ :=
  positionPath1 a j t + tauPath a 0 t * gradPath a 0 j t

theorem positionPath0_realizes (a : Fin 16) (j : Fin 8) :
    Jet.Realizes (positionPath0 a j) (positionJet a 0 j) := by
  have he : positionJet a 0 j = Jet.add (positionJet a 1 j)
    (Jet.mul (tauJet a 0) (gradJet a 0 j)) := position_jet_step a 0 j
  rw [he]
  exact Jet.add_sound (positionPath1_realizes a j)
    (Jet.mul_sound (tauPath_realizes a 0) (gradPath_realizes a 0 j))

def positionPath (a : Fin 16) : Fin 8 → Fin 8 → ℝ → ℝ :=
  ![positionPath0 a, positionPath1 a, positionPath2 a, positionPath3 a, positionPath4 a, positionPath5 a, positionPath6 a, positionPath7 a]

theorem positionPath_realizes (a : Fin 16) (i j : Fin 8) :
    Jet.Realizes (positionPath a i j) (positionJet a i j) := by
  fin_cases i
  · exact positionPath0_realizes a j
  · exact positionPath1_realizes a j
  · exact positionPath2_realizes a j
  · exact positionPath3_realizes a j
  · exact positionPath4_realizes a j
  · exact positionPath5_realizes a j
  · exact positionPath6_realizes a j
  · exact positionPath7_realizes a j

def endpointPath (a : Fin 16) (i j : Fin 8) (t : ℝ) : ℝ :=
  positionPath a i j t + (⟨-1,0⟩ : Q2).real * (massPath a (gapNode i) t * gradPath a i j t)

theorem endpointPath_realizes (a : Fin 16) (i j : Fin 8) :
    Jet.Realizes (endpointPath a i j) (endpointJet a i j) := by
  rw [endpoint_jet_formula]
  exact Jet.add_sound (positionPath_realizes a i j)
    (Jet.mul_sound (Jet.constant _) (Jet.mul_sound (massPath_realizes a _) (gradPath_realizes a i j)))

def targetPath (a : Fin 16) (t : ℝ) : ℝ :=
  (q*q).real * ((massPath a 4 t / pivotPath a 0 t) * (massPath a 4 t / pivotPath a 0 t)) *
    ((massPath a 3 t * massPath a 1 t) / (pivotPath a 1 t * massPath a 4 t)) *
    ((massPath a 5 t * massPath a 2 t) / (pivotPath a 2 t * massPath a 6 t))

theorem targetPath_realizes (a : Fin 16) : Jet.Realizes (targetPath a) (targetJet a) := by
  have ha := Jet.div_sound (massPath_realizes a 4) (pivotPath_realizes a 0) (target_denominators a).1
  have h1 := Jet.div_sound (Jet.mul_sound (massPath_realizes a 3) (massPath_realizes a 1))
    (Jet.mul_sound (pivotPath_realizes a 1) (massPath_realizes a 4)) (target_denominators a).2.1
  have h2 := Jet.div_sound (Jet.mul_sound (massPath_realizes a 5) (massPath_realizes a 2))
    (Jet.mul_sound (pivotPath_realizes a 2) (massPath_realizes a 6)) (target_denominators a).2.2
  exact Jet.mul_sound (Jet.mul_sound (Jet.mul_sound (Jet.constant (q*q)) (Jet.mul_sound ha ha)) h1) h2

theorem targetPath_hasDerivAt (a : Fin 16) : HasDerivAt (targetPath a) (constant a).real 0 := by
  have h := targetPath_realizes a
  rw [target_value_rate] at h
  exact h.2

end
end SilverAudit.HighVariation
