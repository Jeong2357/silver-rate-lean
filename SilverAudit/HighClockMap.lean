-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighGainfree
import Mathlib.Analysis.Calculus.ContDiff.Comp

namespace SilverAudit.HighClockMap
open HighParameters HighVariation HighNeighborhood
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 0

abbrev Coord := Fin 16 → ℝ
def gain (c : Coord) (i : Fin 7) : ℝ := c (gammaRow i)
def skew (c : Coord) (i : Fin 7) : ℝ := c ⟨i.val+8,by omega⟩
def fraction (c : Coord) (i : Fin 7) := ClockSplit.fraction (gain c i) (skew c i)
def mass0 (c : Coord) : ℝ := (HighVariation.mass 0).real*Real.exp (c 0)
def mass1 (c : Coord) : ℝ := mass0 c*fraction c 0*Real.exp (skew c 0)
def mass2 (c : Coord) : ℝ := mass0 c*fraction c 0*Real.exp (-skew c 0)
def mass3 (c : Coord) : ℝ := mass1 c*fraction c 1*Real.exp (skew c 1)
def mass4 (c : Coord) : ℝ := mass1 c*fraction c 1*Real.exp (-skew c 1)
def mass5 (c : Coord) : ℝ := mass2 c*fraction c 2*Real.exp (skew c 2)
def mass6 (c : Coord) : ℝ := mass2 c*fraction c 2*Real.exp (-skew c 2)
def mass7 (c : Coord) : ℝ := mass3 c*fraction c 3*Real.exp (skew c 3)
def mass8 (c : Coord) : ℝ := mass3 c*fraction c 3*Real.exp (-skew c 3)
def mass9 (c : Coord) : ℝ := mass4 c*fraction c 4*Real.exp (skew c 4)
def mass10 (c : Coord) : ℝ := mass4 c*fraction c 4*Real.exp (-skew c 4)
def mass11 (c : Coord) : ℝ := mass5 c*fraction c 5*Real.exp (skew c 5)
def mass12 (c : Coord) : ℝ := mass5 c*fraction c 5*Real.exp (-skew c 5)
def mass13 (c : Coord) : ℝ := mass6 c*fraction c 6*Real.exp (skew c 6)
def mass14 (c : Coord) : ℝ := mass6 c*fraction c 6*Real.exp (-skew c 6)

def mass (c : Coord) : Fin 15 → ℝ :=
  ![mass0 c,mass1 c,mass2 c,mass3 c,mass4 c,mass5 c,mass6 c,mass7 c,mass8 c,mass9 c,mass10 c,mass11 c,mass12 c,mass13 c,mass14 c]
def pivot (c : Coord) (i : Fin 7) : ℝ :=
  mass c (parentNode i)*Real.exp (gain c i)*(fraction c i)^2

theorem fraction_positive (c : Coord) (i : Fin 7) : 0 < fraction c i :=
  split_fraction_positive _ _

theorem mass_left (c : Coord) (i : Fin 7) :
    mass c (childL i)=mass c (parentNode i)*fraction c i*Real.exp (skew c i) := by
  fin_cases i <;> rfl

theorem mass_right (c : Coord) (i : Fin 7) :
    mass c (childR i)=mass c (parentNode i)*fraction c i*Real.exp (-skew c i) := by
  fin_cases i <;> rfl

theorem mass_positive (c : Coord) (i : Fin 15) : 0 < mass c i := by
  have h0 : 0 < mass0 c := by
    apply mul_pos _ (Real.exp_pos _)
    exact Q2.real_pos_of_lower_pos _ (by decide +kernel)
  have h1 : 0 < mass1 c := mul_pos (mul_pos h0 (fraction_positive c 0)) (Real.exp_pos _)
  have h2 : 0 < mass2 c := mul_pos (mul_pos h0 (fraction_positive c 0)) (Real.exp_pos _)
  have h3 : 0 < mass3 c := mul_pos (mul_pos h1 (fraction_positive c 1)) (Real.exp_pos _)
  have h4 : 0 < mass4 c := mul_pos (mul_pos h1 (fraction_positive c 1)) (Real.exp_pos _)
  have h5 : 0 < mass5 c := mul_pos (mul_pos h2 (fraction_positive c 2)) (Real.exp_pos _)
  have h6 : 0 < mass6 c := mul_pos (mul_pos h2 (fraction_positive c 2)) (Real.exp_pos _)
  have h7 : 0 < mass7 c := mul_pos (mul_pos h3 (fraction_positive c 3)) (Real.exp_pos _)
  have h8 : 0 < mass8 c := mul_pos (mul_pos h3 (fraction_positive c 3)) (Real.exp_pos _)
  have h9 : 0 < mass9 c := mul_pos (mul_pos h4 (fraction_positive c 4)) (Real.exp_pos _)
  have h10 : 0 < mass10 c := mul_pos (mul_pos h4 (fraction_positive c 4)) (Real.exp_pos _)
  have h11 : 0 < mass11 c := mul_pos (mul_pos h5 (fraction_positive c 5)) (Real.exp_pos _)
  have h12 : 0 < mass12 c := mul_pos (mul_pos h5 (fraction_positive c 5)) (Real.exp_pos _)
  have h13 : 0 < mass13 c := mul_pos (mul_pos h6 (fraction_positive c 6)) (Real.exp_pos _)
  have h14 : 0 < mass14 c := mul_pos (mul_pos h6 (fraction_positive c 6)) (Real.exp_pos _)
  fin_cases i <;> assumption

theorem pivot_positive (c : Coord) (i : Fin 7) : 0 < pivot c i :=
  mul_pos (mul_pos (mass_positive c _) (Real.exp_pos _)) (sq_pos_of_pos (fraction_positive c i))

theorem mass_conservation (c : Coord) (i : Fin 7) :
    mass c (childL i)+mass c (childR i)+pivot c i=mass c (parentNode i) := by
  have h := split_fraction_equation (gain c i) (skew c i)
  rw [Real.cosh_eq] at h
  rw [mass_left,mass_right]
  dsimp [pivot,fraction]
  linear_combination mass c (parentNode i)*h

theorem gain_equation (c : Coord) (i : Fin 7) :
    pivot c i*mass c (parentNode i) =
      Real.exp (gain c i)*mass c (childL i)*mass c (childR i) := by
  rw [mass_left,mass_right]
  have h : Real.exp (skew c i)*Real.exp (-skew c i)=1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  dsimp [pivot]
  calc
    _ = Real.exp (gain c i)*(mass c (parentNode i))^2*(fraction c i)^2 := by ring
    _ = Real.exp (gain c i)*(mass c (parentNode i))^2*(fraction c i)^2*
        (Real.exp (skew c i)*Real.exp (-skew c i)) := by rw [h,mul_one]
    _ = _ := by ring

@[fun_prop] theorem fraction_contDiff (i : Fin 7) : ContDiff ℝ ∞ (fun c : Coord => fraction c i) := by
  have hs : ContDiff ℝ ∞ (fun c : Coord => skew c i) := by unfold skew; fun_prop
  have hg : ContDiff ℝ ∞ (fun c : Coord => gain c i) := by unfold gain; fun_prop
  unfold fraction ClockSplit.fraction
  apply ContDiff.div contDiff_const
  · exact hs.cosh.add (((hs.cosh.pow 2).add hg.exp).sqrt
        (fun c => ne_of_gt (by positivity)))
  · intro c
    exact ne_of_gt (add_pos_of_pos_of_nonneg (Real.cosh_pos _) (Real.sqrt_nonneg _))

@[fun_prop] theorem mass_contDiff (i : Fin 15) : ContDiff ℝ ∞ (fun c : Coord => mass c i) := by
  have h0 : ContDiff ℝ ∞ mass0 := by unfold mass0; fun_prop
  have h1 : ContDiff ℝ ∞ mass1 := by
    unfold mass1
    exact (h0.mul (fraction_contDiff 0)).mul (by unfold skew; fun_prop)
  have h2 : ContDiff ℝ ∞ mass2 := by
    unfold mass2
    exact (h0.mul (fraction_contDiff 0)).mul (by unfold skew; fun_prop)
  have h3 : ContDiff ℝ ∞ mass3 := by
    unfold mass3
    exact (h1.mul (fraction_contDiff 1)).mul (by unfold skew; fun_prop)
  have h4 : ContDiff ℝ ∞ mass4 := by
    unfold mass4
    exact (h1.mul (fraction_contDiff 1)).mul (by unfold skew; fun_prop)
  have h5 : ContDiff ℝ ∞ mass5 := by
    unfold mass5
    exact (h2.mul (fraction_contDiff 2)).mul (by unfold skew; fun_prop)
  have h6 : ContDiff ℝ ∞ mass6 := by
    unfold mass6
    exact (h2.mul (fraction_contDiff 2)).mul (by unfold skew; fun_prop)
  have h7 : ContDiff ℝ ∞ mass7 := by
    unfold mass7
    exact (h3.mul (fraction_contDiff 3)).mul (by unfold skew; fun_prop)
  have h8 : ContDiff ℝ ∞ mass8 := by
    unfold mass8
    exact (h3.mul (fraction_contDiff 3)).mul (by unfold skew; fun_prop)
  have h9 : ContDiff ℝ ∞ mass9 := by
    unfold mass9
    exact (h4.mul (fraction_contDiff 4)).mul (by unfold skew; fun_prop)
  have h10 : ContDiff ℝ ∞ mass10 := by
    unfold mass10
    exact (h4.mul (fraction_contDiff 4)).mul (by unfold skew; fun_prop)
  have h11 : ContDiff ℝ ∞ mass11 := by
    unfold mass11
    exact (h5.mul (fraction_contDiff 5)).mul (by unfold skew; fun_prop)
  have h12 : ContDiff ℝ ∞ mass12 := by
    unfold mass12
    exact (h5.mul (fraction_contDiff 5)).mul (by unfold skew; fun_prop)
  have h13 : ContDiff ℝ ∞ mass13 := by
    unfold mass13
    exact (h6.mul (fraction_contDiff 6)).mul (by unfold skew; fun_prop)
  have h14 : ContDiff ℝ ∞ mass14 := by
    unfold mass14
    exact (h6.mul (fraction_contDiff 6)).mul (by unfold skew; fun_prop)
  fin_cases i <;> assumption

@[fun_prop] theorem pivot_contDiff (i : Fin 7) : ContDiff ℝ ∞ (fun c : Coord => pivot c i) := by
  unfold pivot
  exact ((mass_contDiff _).mul (by unfold gain; fun_prop)).mul ((fraction_contDiff _).pow 2)

def parameters (c : Coord) : Param :=
  ![mass c 4/pivot c 0,mass c 3,mass c 4,pivot c 1,
    mass c 5,mass c 6,pivot c 2,mass c 7,pivot c 3,
    mass c 9,pivot c 4,mass c 11,pivot c 5,mass c 13,pivot c 6,c 15]

@[fun_prop] theorem parameters_contDiff : ContDiff ℝ ∞ parameters := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [parameters]
  all_goals first
    | exact (mass_contDiff _).div (pivot_contDiff _) (fun c => ne_of_gt (pivot_positive c _))
    | exact mass_contDiff _
    | exact pivot_contDiff _
    | exact contDiff_apply ℝ ℝ _

def axis (a : Fin 16) (t : ℝ) : Coord := fun i => if a=i then t else 0

theorem gain_axis (a : Fin 16) (t : ℝ) (i : Fin 7) :
    gain (axis a t) i = (gamma a i).real*t := by
  simp [gain,axis,gamma,gammaRow,Fin.ext_iff,apply_ite Q2.real,ite_mul]

theorem skew_axis (a : Fin 16) (t : ℝ) (i : Fin 7) :
    skew (axis a t) i = (sigma a i).real*t := by
  simp [skew,axis,sigma,Fin.ext_iff,apply_ite Q2.real,ite_mul]

theorem mass_axis (a : Fin 16) (t : ℝ) (i : Fin 15) :
    mass (axis a t) i=massPath a i t := by
  have h0 : mass0 (axis a t)=massPath0 a t := by
    simp [mass0,massPath0,axis]
  have h1 : mass1 (axis a t)=massPath1 a t := by
    dsimp [mass1,massPath1,ClockSplit.left]
    rw [h0]
    simp only [fraction,gain_axis,skew_axis,neg_mul]
  have h2 : mass2 (axis a t)=massPath2 a t := by
    dsimp [mass2,massPath2,ClockSplit.right]
    rw [h0]
    simp only [fraction,gain_axis,skew_axis,neg_mul]
  have h3 : mass3 (axis a t)=massPath3 a t := by
    dsimp [mass3,massPath3,ClockSplit.left]
    rw [h1]
    simp only [fraction,gain_axis,skew_axis,neg_mul]
  have h4 : mass4 (axis a t)=massPath4 a t := by
    dsimp [mass4,massPath4,ClockSplit.right]
    rw [h1]
    simp only [fraction,gain_axis,skew_axis,neg_mul]
  have h5 : mass5 (axis a t)=massPath5 a t := by
    dsimp [mass5,massPath5,ClockSplit.left]
    rw [h2]
    simp only [fraction,gain_axis,skew_axis,neg_mul]
  have h6 : mass6 (axis a t)=massPath6 a t := by
    dsimp [mass6,massPath6,ClockSplit.right]
    rw [h2]
    simp only [fraction,gain_axis,skew_axis,neg_mul]
  have h7 : mass7 (axis a t)=massPath7 a t := by
    dsimp [mass7,massPath7,ClockSplit.left]
    rw [h3]
    simp only [fraction,gain_axis,skew_axis,neg_mul]
  have h8 : mass8 (axis a t)=massPath8 a t := by
    dsimp [mass8,massPath8,ClockSplit.right]
    rw [h3]
    simp only [fraction,gain_axis,skew_axis,neg_mul]
  have h9 : mass9 (axis a t)=massPath9 a t := by
    dsimp [mass9,massPath9,ClockSplit.left]
    rw [h4]
    simp only [fraction,gain_axis,skew_axis,neg_mul]
  have h10 : mass10 (axis a t)=massPath10 a t := by
    dsimp [mass10,massPath10,ClockSplit.right]
    rw [h4]
    simp only [fraction,gain_axis,skew_axis,neg_mul]
  have h11 : mass11 (axis a t)=massPath11 a t := by
    dsimp [mass11,massPath11,ClockSplit.left]
    rw [h5]
    simp only [fraction,gain_axis,skew_axis,neg_mul]
  have h12 : mass12 (axis a t)=massPath12 a t := by
    dsimp [mass12,massPath12,ClockSplit.right]
    rw [h5]
    simp only [fraction,gain_axis,skew_axis,neg_mul]
  have h13 : mass13 (axis a t)=massPath13 a t := by
    dsimp [mass13,massPath13,ClockSplit.left]
    rw [h6]
    simp only [fraction,gain_axis,skew_axis,neg_mul]
  have h14 : mass14 (axis a t)=massPath14 a t := by
    dsimp [mass14,massPath14,ClockSplit.right]
    rw [h6]
    simp only [fraction,gain_axis,skew_axis,neg_mul]
  fin_cases i <;> assumption

theorem pivot_axis (a : Fin 16) (t : ℝ) (i : Fin 7) :
    pivot (axis a t) i=HighVariation.pivotPath a i t := by
  simp only [pivot,mass_axis,fraction,gain_axis,skew_axis,HighVariation.pivotPath,ClockSplit.pivot]

theorem parameters_axis (a : Fin 16) (t : ℝ) :
    parameters (axis a t)=parameterPath a t := by
  simp only [parameters,mass_axis,pivot_axis,parameterPath,axis]

theorem parameters_zero : parameters 0=HighParameters.reference := by
  have h : axis 0 0=0 := by ext i; simp [axis]
  rw [← h,parameters_axis,parameterPath_zero]

theorem gap_parameters (c : Coord) (i : Fin 8) :
    gap (parameters c) i=mass c (gapNode i) := by
  have h3 := mass_conservation c 3
  have h4 := mass_conservation c 4
  have h5 := mass_conservation c 5
  have h6 := mass_conservation c 6
  change mass c 7+mass c 8+pivot c 3=mass c 3 at h3
  change mass c 9+mass c 10+pivot c 4=mass c 4 at h4
  change mass c 11+mass c 12+pivot c 5=mass c 5 at h5
  change mass c 13+mass c 14+pivot c 6=mass c 6 at h6
  fin_cases i <;> dsimp [gap,parameters,gapNode] <;> linarith

theorem pivot_parameters (c : Coord) (i : Fin 7) :
    HighParameters.pivot (parameters c) i=pivot c (pivotOrder i) := by
  have hm : mass c 4 ≠ 0 := ne_of_gt (mass_positive c 4)
  fin_cases i <;> dsimp [HighParameters.pivot,parameters,pivotOrder]
  field_simp

theorem left_mass (c : Coord) (i : Fin 7) :
    EightStage.leftMass (gap (parameters c)) (HighParameters.pivot (parameters c)) i =
      mass c (childL (pivotOrder i)) := by
  have h1 := mass_conservation c 1
  have h3 := mass_conservation c 3
  have h4 := mass_conservation c 4
  have h5 := mass_conservation c 5
  change mass c 3+mass c 4+pivot c 1=mass c 1 at h1
  change mass c 7+mass c 8+pivot c 3=mass c 3 at h3
  change mass c 9+mass c 10+pivot c 4=mass c 4 at h4
  change mass c 11+mass c 12+pivot c 5=mass c 5 at h5
  fin_cases i <;>
    simp [EightStage.leftMass,gap_parameters,pivot_parameters,pivotOrder,gapNode,childL] <;> linarith

theorem right_mass (c : Coord) (i : Fin 7) :
    EightStage.rightMass (gap (parameters c)) (HighParameters.pivot (parameters c)) i =
      mass c (childR (pivotOrder i)) := by
  have h2 := mass_conservation c 2
  have h4 := mass_conservation c 4
  have h5 := mass_conservation c 5
  have h6 := mass_conservation c 6
  change mass c 5+mass c 6+pivot c 2=mass c 2 at h2
  change mass c 9+mass c 10+pivot c 4=mass c 4 at h4
  change mass c 11+mass c 12+pivot c 5=mass c 5 at h5
  change mass c 13+mass c 14+pivot c 6=mass c 6 at h6
  fin_cases i <;>
    simp [EightStage.rightMass,gap_parameters,pivot_parameters,pivotOrder,gapNode,childR] <;> linarith

theorem total_mass (c : Coord) (i : Fin 7) :
    EightStage.totalMass (gap (parameters c)) (HighParameters.pivot (parameters c)) i =
      mass c (parentNode (pivotOrder i)) := by
  rw [EightStage.totalMass,left_mass,right_mass,pivot_parameters,mass_conservation]

theorem parameters_gainfree (c : Coord) (hg : ∀ i, gain c i=0) : Gainfree (parameters c) := by
  intro i
  rw [pivot_parameters,total_mass,left_mass,right_mass,gain_equation,hg,Real.exp_zero,one_mul]

end
end SilverAudit.HighClockMap

