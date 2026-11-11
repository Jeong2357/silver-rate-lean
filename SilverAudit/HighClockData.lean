-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighVariationData

namespace SilverAudit.HighVariation
open SilverAudit.High
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def leftRate (m dm γ σ : Q2) : Q2 :=
  dm * q + m * (-(q*q) * Q2.s * ⟨1/4,0⟩ * γ) + m * q * σ

def rightRate (m dm γ σ : Q2) : Q2 :=
  dm * q + m * (-(q*q) * Q2.s * ⟨1/4,0⟩ * γ) - m * q * σ

def pivotRate (m dm γ : Q2) : Q2 :=
  dm * (q*q) + m * (q*q) * (Q2.s * ⟨1/2,0⟩) * γ

theorem root_mass_rate : ∀ a, dMass a 0 = mass 0 * (if a = 0 then 1 else 0) := by
  decide +kernel

theorem mass_left_rate : ∀ a n,
    dMass a (childL n) = leftRate (mass (parentNode n)) (dMass a (parentNode n))
      (gamma a n) (sigma a n) := by decide +kernel

theorem mass_right_rate : ∀ a n,
    dMass a (childR n) = rightRate (mass (parentNode n)) (dMass a (parentNode n))
      (gamma a n) (sigma a n) := by decide +kernel

theorem pivot_rate : ∀ a n,
    dPivot a n = pivotRate (mass (parentNode n)) (dMass a (parentNode n)) (gamma a n) := by
  decide +kernel

end SilverAudit.HighVariation
