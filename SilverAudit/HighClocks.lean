-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighClockData
import SilverAudit.ClockSplit

namespace SilverAudit.HighVariation
noncomputable section
set_option maxHeartbeats 0

theorem real_q : SilverAudit.High.q.real = ClockSplit.q := by
  simp [SilverAudit.High.q, ClockSplit.q]

theorem left_value_Q {M : ℝ → ℝ} {m : Q2} (h0 : M 0 = m.real) (γ σ : Q2) :
    ClockSplit.left M γ.real σ.real 0 = (m * SilverAudit.High.q).real := by
  simp [ClockSplit.left, h0, real_q]

theorem right_value_Q {M : ℝ → ℝ} {m : Q2} (h0 : M 0 = m.real) (γ σ : Q2) :
    ClockSplit.right M γ.real σ.real 0 = (m * SilverAudit.High.q).real := by
  simp [ClockSplit.right, h0, real_q]

theorem left_hasDerivAt_Q {M : ℝ → ℝ} {m dm : Q2} (h0 : M 0 = m.real)
    (hM : HasDerivAt M dm.real 0) (γ σ : Q2) :
    HasDerivAt (ClockSplit.left M γ.real σ.real) (leftRate m dm γ σ).real 0 := by
  convert! ClockSplit.left_hasDerivAt hM γ.real σ.real using 1
  rw [h0]
  simp only [leftRate, Q2.real_add, Q2.real_mul, Q2.real_neg, Q2.real_s, real_q]
  norm_num [Q2.real]
  ring

theorem right_hasDerivAt_Q {M : ℝ → ℝ} {m dm : Q2} (h0 : M 0 = m.real)
    (hM : HasDerivAt M dm.real 0) (γ σ : Q2) :
    HasDerivAt (ClockSplit.right M γ.real σ.real) (rightRate m dm γ σ).real 0 := by
  convert! ClockSplit.right_hasDerivAt hM γ.real σ.real using 1
  rw [h0]
  simp only [rightRate, Q2.real_sub, Q2.real_add, Q2.real_mul, Q2.real_neg, Q2.real_s, real_q]
  norm_num [Q2.real]
  ring

def massPath0 (a : Fin 16) (t : ℝ) : ℝ :=
  (mass 0).real * Real.exp ((if a = 0 then (1 : ℝ) else 0) * t)

theorem massPath0_zero (a : Fin 16) : massPath0 a 0 = (mass 0).real := by
  simp [massPath0]

theorem massPath0_hasDerivAt (a : Fin 16) : HasDerivAt (massPath0 a) (dMass a 0).real 0 := by
  rw [root_mass_rate, Q2.real_mul]
  have h := (((hasDerivAt_id (0 : ℝ)).const_mul
    (if a = 0 then (1 : ℝ) else 0)).exp).const_mul (mass 0).real
  convert! h using 1
  split_ifs <;> simp_all

def massPath1 (a : Fin 16) : ℝ → ℝ :=
  ClockSplit.left (massPath0 a) (gamma a 0).real (sigma a 0).real

theorem massPath1_zero (a : Fin 16) : massPath1 a 0 = (mass 1).real := by
  have h := left_value_Q (massPath0_zero a) (gamma a 0) (sigma a 0)
  have hh : mass 1 = mass 0 * SilverAudit.High.q := (mass_tree.2 0).1
  rw [← hh] at h
  exact h

theorem massPath1_hasDerivAt (a : Fin 16) : HasDerivAt (massPath1 a) (dMass a 1).real 0 := by
  have h := left_hasDerivAt_Q (massPath0_zero a) (massPath0_hasDerivAt a) (gamma a 0) (sigma a 0)
  have hh : dMass a 1 = leftRate (mass 0) (dMass a 0) (gamma a 0) (sigma a 0) := mass_left_rate a 0
  rw [← hh] at h
  exact h

def massPath2 (a : Fin 16) : ℝ → ℝ :=
  ClockSplit.right (massPath0 a) (gamma a 0).real (sigma a 0).real

theorem massPath2_zero (a : Fin 16) : massPath2 a 0 = (mass 2).real := by
  have h := right_value_Q (massPath0_zero a) (gamma a 0) (sigma a 0)
  have hh : mass 2 = mass 0 * SilverAudit.High.q := (mass_tree.2 0).2.1
  rw [← hh] at h
  exact h

theorem massPath2_hasDerivAt (a : Fin 16) : HasDerivAt (massPath2 a) (dMass a 2).real 0 := by
  have h := right_hasDerivAt_Q (massPath0_zero a) (massPath0_hasDerivAt a) (gamma a 0) (sigma a 0)
  have hh : dMass a 2 = rightRate (mass 0) (dMass a 0) (gamma a 0) (sigma a 0) := mass_right_rate a 0
  rw [← hh] at h
  exact h

def massPath3 (a : Fin 16) : ℝ → ℝ :=
  ClockSplit.left (massPath1 a) (gamma a 1).real (sigma a 1).real

theorem massPath3_zero (a : Fin 16) : massPath3 a 0 = (mass 3).real := by
  have h := left_value_Q (massPath1_zero a) (gamma a 1) (sigma a 1)
  have hh : mass 3 = mass 1 * SilverAudit.High.q := (mass_tree.2 1).1
  rw [← hh] at h
  exact h

theorem massPath3_hasDerivAt (a : Fin 16) : HasDerivAt (massPath3 a) (dMass a 3).real 0 := by
  have h := left_hasDerivAt_Q (massPath1_zero a) (massPath1_hasDerivAt a) (gamma a 1) (sigma a 1)
  have hh : dMass a 3 = leftRate (mass 1) (dMass a 1) (gamma a 1) (sigma a 1) := mass_left_rate a 1
  rw [← hh] at h
  exact h

def massPath4 (a : Fin 16) : ℝ → ℝ :=
  ClockSplit.right (massPath1 a) (gamma a 1).real (sigma a 1).real

theorem massPath4_zero (a : Fin 16) : massPath4 a 0 = (mass 4).real := by
  have h := right_value_Q (massPath1_zero a) (gamma a 1) (sigma a 1)
  have hh : mass 4 = mass 1 * SilverAudit.High.q := (mass_tree.2 1).2.1
  rw [← hh] at h
  exact h

theorem massPath4_hasDerivAt (a : Fin 16) : HasDerivAt (massPath4 a) (dMass a 4).real 0 := by
  have h := right_hasDerivAt_Q (massPath1_zero a) (massPath1_hasDerivAt a) (gamma a 1) (sigma a 1)
  have hh : dMass a 4 = rightRate (mass 1) (dMass a 1) (gamma a 1) (sigma a 1) := mass_right_rate a 1
  rw [← hh] at h
  exact h

def massPath5 (a : Fin 16) : ℝ → ℝ :=
  ClockSplit.left (massPath2 a) (gamma a 2).real (sigma a 2).real

theorem massPath5_zero (a : Fin 16) : massPath5 a 0 = (mass 5).real := by
  have h := left_value_Q (massPath2_zero a) (gamma a 2) (sigma a 2)
  have hh : mass 5 = mass 2 * SilverAudit.High.q := (mass_tree.2 2).1
  rw [← hh] at h
  exact h

theorem massPath5_hasDerivAt (a : Fin 16) : HasDerivAt (massPath5 a) (dMass a 5).real 0 := by
  have h := left_hasDerivAt_Q (massPath2_zero a) (massPath2_hasDerivAt a) (gamma a 2) (sigma a 2)
  have hh : dMass a 5 = leftRate (mass 2) (dMass a 2) (gamma a 2) (sigma a 2) := mass_left_rate a 2
  rw [← hh] at h
  exact h

def massPath6 (a : Fin 16) : ℝ → ℝ :=
  ClockSplit.right (massPath2 a) (gamma a 2).real (sigma a 2).real

theorem massPath6_zero (a : Fin 16) : massPath6 a 0 = (mass 6).real := by
  have h := right_value_Q (massPath2_zero a) (gamma a 2) (sigma a 2)
  have hh : mass 6 = mass 2 * SilverAudit.High.q := (mass_tree.2 2).2.1
  rw [← hh] at h
  exact h

theorem massPath6_hasDerivAt (a : Fin 16) : HasDerivAt (massPath6 a) (dMass a 6).real 0 := by
  have h := right_hasDerivAt_Q (massPath2_zero a) (massPath2_hasDerivAt a) (gamma a 2) (sigma a 2)
  have hh : dMass a 6 = rightRate (mass 2) (dMass a 2) (gamma a 2) (sigma a 2) := mass_right_rate a 2
  rw [← hh] at h
  exact h

def massPath7 (a : Fin 16) : ℝ → ℝ :=
  ClockSplit.left (massPath3 a) (gamma a 3).real (sigma a 3).real

theorem massPath7_zero (a : Fin 16) : massPath7 a 0 = (mass 7).real := by
  have h := left_value_Q (massPath3_zero a) (gamma a 3) (sigma a 3)
  have hh : mass 7 = mass 3 * SilverAudit.High.q := (mass_tree.2 3).1
  rw [← hh] at h
  exact h

theorem massPath7_hasDerivAt (a : Fin 16) : HasDerivAt (massPath7 a) (dMass a 7).real 0 := by
  have h := left_hasDerivAt_Q (massPath3_zero a) (massPath3_hasDerivAt a) (gamma a 3) (sigma a 3)
  have hh : dMass a 7 = leftRate (mass 3) (dMass a 3) (gamma a 3) (sigma a 3) := mass_left_rate a 3
  rw [← hh] at h
  exact h

def massPath8 (a : Fin 16) : ℝ → ℝ :=
  ClockSplit.right (massPath3 a) (gamma a 3).real (sigma a 3).real

theorem massPath8_zero (a : Fin 16) : massPath8 a 0 = (mass 8).real := by
  have h := right_value_Q (massPath3_zero a) (gamma a 3) (sigma a 3)
  have hh : mass 8 = mass 3 * SilverAudit.High.q := (mass_tree.2 3).2.1
  rw [← hh] at h
  exact h

theorem massPath8_hasDerivAt (a : Fin 16) : HasDerivAt (massPath8 a) (dMass a 8).real 0 := by
  have h := right_hasDerivAt_Q (massPath3_zero a) (massPath3_hasDerivAt a) (gamma a 3) (sigma a 3)
  have hh : dMass a 8 = rightRate (mass 3) (dMass a 3) (gamma a 3) (sigma a 3) := mass_right_rate a 3
  rw [← hh] at h
  exact h

def massPath9 (a : Fin 16) : ℝ → ℝ :=
  ClockSplit.left (massPath4 a) (gamma a 4).real (sigma a 4).real

theorem massPath9_zero (a : Fin 16) : massPath9 a 0 = (mass 9).real := by
  have h := left_value_Q (massPath4_zero a) (gamma a 4) (sigma a 4)
  have hh : mass 9 = mass 4 * SilverAudit.High.q := (mass_tree.2 4).1
  rw [← hh] at h
  exact h

theorem massPath9_hasDerivAt (a : Fin 16) : HasDerivAt (massPath9 a) (dMass a 9).real 0 := by
  have h := left_hasDerivAt_Q (massPath4_zero a) (massPath4_hasDerivAt a) (gamma a 4) (sigma a 4)
  have hh : dMass a 9 = leftRate (mass 4) (dMass a 4) (gamma a 4) (sigma a 4) := mass_left_rate a 4
  rw [← hh] at h
  exact h

def massPath10 (a : Fin 16) : ℝ → ℝ :=
  ClockSplit.right (massPath4 a) (gamma a 4).real (sigma a 4).real

theorem massPath10_zero (a : Fin 16) : massPath10 a 0 = (mass 10).real := by
  have h := right_value_Q (massPath4_zero a) (gamma a 4) (sigma a 4)
  have hh : mass 10 = mass 4 * SilverAudit.High.q := (mass_tree.2 4).2.1
  rw [← hh] at h
  exact h

theorem massPath10_hasDerivAt (a : Fin 16) : HasDerivAt (massPath10 a) (dMass a 10).real 0 := by
  have h := right_hasDerivAt_Q (massPath4_zero a) (massPath4_hasDerivAt a) (gamma a 4) (sigma a 4)
  have hh : dMass a 10 = rightRate (mass 4) (dMass a 4) (gamma a 4) (sigma a 4) := mass_right_rate a 4
  rw [← hh] at h
  exact h

def massPath11 (a : Fin 16) : ℝ → ℝ :=
  ClockSplit.left (massPath5 a) (gamma a 5).real (sigma a 5).real

theorem massPath11_zero (a : Fin 16) : massPath11 a 0 = (mass 11).real := by
  have h := left_value_Q (massPath5_zero a) (gamma a 5) (sigma a 5)
  have hh : mass 11 = mass 5 * SilverAudit.High.q := (mass_tree.2 5).1
  rw [← hh] at h
  exact h

theorem massPath11_hasDerivAt (a : Fin 16) : HasDerivAt (massPath11 a) (dMass a 11).real 0 := by
  have h := left_hasDerivAt_Q (massPath5_zero a) (massPath5_hasDerivAt a) (gamma a 5) (sigma a 5)
  have hh : dMass a 11 = leftRate (mass 5) (dMass a 5) (gamma a 5) (sigma a 5) := mass_left_rate a 5
  rw [← hh] at h
  exact h

def massPath12 (a : Fin 16) : ℝ → ℝ :=
  ClockSplit.right (massPath5 a) (gamma a 5).real (sigma a 5).real

theorem massPath12_zero (a : Fin 16) : massPath12 a 0 = (mass 12).real := by
  have h := right_value_Q (massPath5_zero a) (gamma a 5) (sigma a 5)
  have hh : mass 12 = mass 5 * SilverAudit.High.q := (mass_tree.2 5).2.1
  rw [← hh] at h
  exact h

theorem massPath12_hasDerivAt (a : Fin 16) : HasDerivAt (massPath12 a) (dMass a 12).real 0 := by
  have h := right_hasDerivAt_Q (massPath5_zero a) (massPath5_hasDerivAt a) (gamma a 5) (sigma a 5)
  have hh : dMass a 12 = rightRate (mass 5) (dMass a 5) (gamma a 5) (sigma a 5) := mass_right_rate a 5
  rw [← hh] at h
  exact h

def massPath13 (a : Fin 16) : ℝ → ℝ :=
  ClockSplit.left (massPath6 a) (gamma a 6).real (sigma a 6).real

theorem massPath13_zero (a : Fin 16) : massPath13 a 0 = (mass 13).real := by
  have h := left_value_Q (massPath6_zero a) (gamma a 6) (sigma a 6)
  have hh : mass 13 = mass 6 * SilverAudit.High.q := (mass_tree.2 6).1
  rw [← hh] at h
  exact h

theorem massPath13_hasDerivAt (a : Fin 16) : HasDerivAt (massPath13 a) (dMass a 13).real 0 := by
  have h := left_hasDerivAt_Q (massPath6_zero a) (massPath6_hasDerivAt a) (gamma a 6) (sigma a 6)
  have hh : dMass a 13 = leftRate (mass 6) (dMass a 6) (gamma a 6) (sigma a 6) := mass_left_rate a 6
  rw [← hh] at h
  exact h

def massPath14 (a : Fin 16) : ℝ → ℝ :=
  ClockSplit.right (massPath6 a) (gamma a 6).real (sigma a 6).real

theorem massPath14_zero (a : Fin 16) : massPath14 a 0 = (mass 14).real := by
  have h := right_value_Q (massPath6_zero a) (gamma a 6) (sigma a 6)
  have hh : mass 14 = mass 6 * SilverAudit.High.q := (mass_tree.2 6).2.1
  rw [← hh] at h
  exact h

theorem massPath14_hasDerivAt (a : Fin 16) : HasDerivAt (massPath14 a) (dMass a 14).real 0 := by
  have h := right_hasDerivAt_Q (massPath6_zero a) (massPath6_hasDerivAt a) (gamma a 6) (sigma a 6)
  have hh : dMass a 14 = rightRate (mass 6) (dMass a 6) (gamma a 6) (sigma a 6) := mass_right_rate a 6
  rw [← hh] at h
  exact h

def massPath (a : Fin 16) : Fin 15 → ℝ → ℝ :=
  ![massPath0 a, massPath1 a, massPath2 a, massPath3 a, massPath4 a, massPath5 a, massPath6 a, massPath7 a, massPath8 a, massPath9 a, massPath10 a, massPath11 a, massPath12 a, massPath13 a, massPath14 a]

theorem massPath_zero (a : Fin 16) (i : Fin 15) : massPath a i 0 = (mass i).real := by
  fin_cases i
  · exact massPath0_zero a
  · exact massPath1_zero a
  · exact massPath2_zero a
  · exact massPath3_zero a
  · exact massPath4_zero a
  · exact massPath5_zero a
  · exact massPath6_zero a
  · exact massPath7_zero a
  · exact massPath8_zero a
  · exact massPath9_zero a
  · exact massPath10_zero a
  · exact massPath11_zero a
  · exact massPath12_zero a
  · exact massPath13_zero a
  · exact massPath14_zero a

theorem massPath_hasDerivAt (a : Fin 16) (i : Fin 15) :
    HasDerivAt (massPath a i) (dMass a i).real 0 := by
  fin_cases i
  · exact massPath0_hasDerivAt a
  · exact massPath1_hasDerivAt a
  · exact massPath2_hasDerivAt a
  · exact massPath3_hasDerivAt a
  · exact massPath4_hasDerivAt a
  · exact massPath5_hasDerivAt a
  · exact massPath6_hasDerivAt a
  · exact massPath7_hasDerivAt a
  · exact massPath8_hasDerivAt a
  · exact massPath9_hasDerivAt a
  · exact massPath10_hasDerivAt a
  · exact massPath11_hasDerivAt a
  · exact massPath12_hasDerivAt a
  · exact massPath13_hasDerivAt a
  · exact massPath14_hasDerivAt a

def pivotPath (a : Fin 16) (i : Fin 7) : ℝ → ℝ :=
  ClockSplit.pivot (massPath a (parentNode i)) (gamma a i).real (sigma a i).real

theorem pivotPath_zero (a : Fin 16) (i : Fin 7) : pivotPath a i 0 = (pivot i).real := by
  rw [(mass_tree.2 i).2.2]
  simp [pivotPath, ClockSplit.pivot, massPath_zero, Q2.real_mul, real_q, pow_two, mul_assoc]

theorem pivotPath_hasDerivAt (a : Fin 16) (i : Fin 7) :
    HasDerivAt (pivotPath a i) (dPivot a i).real 0 := by
  rw [pivot_rate]
  convert! ClockSplit.pivot_hasDerivAt (massPath_hasDerivAt a (parentNode i))
    (gamma a i).real (sigma a i).real using 1
  rw [massPath_zero]
  simp only [pivotRate, Q2.real_add, Q2.real_mul, Q2.real_s, real_q]
  norm_num [Q2.real]
  ring

end
end SilverAudit.HighVariation
