-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighVariationData
import SilverAudit.QuadraticJet

namespace SilverAudit.HighVariation
open SilverAudit.High SilverAudit.HighAffine
open Q2
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def massJet (a : Fin 16) (i : Fin 15) : Jet := ⟨mass i, dMass a i⟩
def pivotJet (a : Fin 16) (i : Fin 7) : Jet := ⟨pivot i, dPivot a i⟩
def gradJet (a : Fin 16) (i j : Fin 8) : Jet := ⟨grad i j, dGrad a i j⟩
def positionJet (a : Fin 16) (i j : Fin 8) : Jet := ⟨x i j, dPosition a i j⟩
def endpointJet (a : Fin 16) (i j : Fin 8) : Jet := ⟨z i 1 j, dEndpoint a i j⟩
def tauJet (a : Fin 16) (i : Fin 7) : Jet :=
  Jet.add (massJet a (gapNode i.castSucc)) (pivotJet a (pivotOrder i))

def targetJet (a : Fin 16) : Jet :=
  let aj := Jet.div (massJet a 4) (pivotJet a 0)
  Jet.mul
    (Jet.mul
      (Jet.mul (Jet.const (q*q)) (Jet.mul aj aj))
      (Jet.div (Jet.mul (massJet a 3) (massJet a 1))
        (Jet.mul (pivotJet a 1) (massJet a 4))))
    (Jet.div (Jet.mul (massJet a 5) (massJet a 2))
      (Jet.mul (pivotJet a 2) (massJet a 6)))

theorem gradient_jet_formula : ∀ a i j, gradJet a i j =
    if i = 7 then Jet.div (Jet.const (grad i j)) (massJet a 6)
    else Jet.const (grad i j) := by decide +kernel

theorem gradient_denominator : ∀ a, (massJet a 6).value.norm ≠ 0 := by decide +kernel

theorem position_jet_last : ∀ a j, positionJet a 7 j =
    Jet.mul (massJet a 14) (gradJet a 7 j) := by decide +kernel

theorem position_jet_step : ∀ a i j, positionJet a i.castSucc j =
    Jet.add (positionJet a i.succ j) (Jet.mul (tauJet a i) (gradJet a i.castSucc j)) := by
  decide +kernel

theorem endpoint_jet_formula : ∀ a i j, endpointJet a i j =
    Jet.add (positionJet a i j)
      (Jet.mul (Jet.const ⟨-1,0⟩) (Jet.mul (massJet a (gapNode i)) (gradJet a i j))) := by
  decide +kernel

theorem target_denominators : ∀ a,
    (pivotJet a 0).value.norm ≠ 0 ∧
    (Jet.mul (pivotJet a 1) (massJet a 4)).value.norm ≠ 0 ∧
    (Jet.mul (pivotJet a 2) (massJet a 6)).value.norm ≠ 0 := by decide +kernel

theorem target_value_rate : ∀ a, targetJet a = ⟨D, constant a⟩ := by decide +kernel

theorem reference_affine_certificate : ∀ i,
    Q2.sum 43 (fun k => A i k * xi0 k) = (if i = 23 then 1 else 0) := by decide +kernel

end SilverAudit.HighVariation
