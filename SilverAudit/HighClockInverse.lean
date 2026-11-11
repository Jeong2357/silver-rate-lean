-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighGainEstimate
import SilverAudit.ClockInverse

namespace SilverAudit.HighClockMap
open HighParameters HighAffine HighVariation HighNeighborhood
open scoped BigOperators Topology ContDiff
noncomputable section
set_option maxHeartbeats 400000

def massOf (θ : Param) : Fin 15 → ℝ :=
  ![(θ 1+θ 2+θ 3)+(θ 4+θ 5+θ 6)+θ 2/θ 0,
    θ 1+θ 2+θ 3,θ 4+θ 5+θ 6,θ 1,θ 2,θ 4,θ 5,
    gap θ 0,gap θ 1,gap θ 2,gap θ 3,gap θ 4,gap θ 5,gap θ 6,gap θ 7]
def pivotOf (θ : Param) : Fin 7 → ℝ := ![θ 2/θ 0,θ 3,θ 6,θ 8,θ 10,θ 12,θ 14]
def chronological : Fin 7 → Fin 7 := ![3,1,5,0,2,4,6]

theorem pivotOf_eq (θ : Param) (i : Fin 7) :
    pivotOf θ i=HighParameters.pivot θ (chronological i) := by fin_cases i <;> rfl

theorem massOf_leaf (θ : Param) (i : Fin 8) : massOf θ (gapNode i)=gap θ i := by
  fin_cases i <;> rfl

theorem massOf_conservation (θ : Param) (i : Fin 7) :
    massOf θ (childL i)+massOf θ (childR i)+pivotOf θ i=massOf θ (parentNode i) := by
  fin_cases i <;> dsimp [massOf,pivotOf,gap,childL,childR,parentNode] <;> ring

theorem pivotOf_positive (θ : Param) (hp : ParametersPositive θ) (i : Fin 7) : 0 < pivotOf θ i := by
  rw [pivotOf_eq]
  exact hp.2.2.2.2.2 _

theorem massOf_positive (θ : Param) (hp : ParametersPositive θ) (i : Fin 15) : 0 < massOf θ i := by
  have hl (j : Fin 8) : 0 < massOf θ (gapNode j) := by rw [massOf_leaf]; exact hp.2.2.2.2.1 _
  have hn (j : Fin 7) (hL : 0 < massOf θ (childL j)) (hR : 0 < massOf θ (childR j)) :
      0 < massOf θ (parentNode j) := by
    rw [← massOf_conservation]
    exact add_pos (add_pos hL hR) (pivotOf_positive θ hp j)
  have h3 := hn 3 (hl 0) (hl 1)
  have h4 := hn 4 (hl 2) (hl 3)
  have h5 := hn 5 (hl 4) (hl 5)
  have h6 := hn 6 (hl 6) (hl 7)
  have h1 := hn 1 h3 h4
  have h2 := hn 2 h5 h6
  have h0 := hn 0 h1 h2
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact hl 0
  · exact hl 1
  · exact hl 2
  · exact hl 3
  · exact hl 4
  · exact hl 5
  · exact hl 6
  · exact hl 7

def gainOf (θ : Param) (i : Fin 7) : ℝ :=
  Real.log (pivotOf θ i*massOf θ (parentNode i)/(massOf θ (childL i)*massOf θ (childR i)))
def skewOf (θ : Param) (i : Fin 7) : ℝ :=
  Real.log (massOf θ (childL i)/massOf θ (childR i))/2
def inverse (θ : Param) : Coord :=
  ![Real.log (massOf θ 0/(HighVariation.mass 0).real),
    gainOf θ 0,gainOf θ 1,gainOf θ 2,gainOf θ 3,gainOf θ 4,gainOf θ 5,gainOf θ 6,
    skewOf θ 0,skewOf θ 1,skewOf θ 2,skewOf θ 3,skewOf θ 4,skewOf θ 5,skewOf θ 6,θ 15]

theorem gain_inverse (θ : Param) (i : Fin 7) : gain (inverse θ) i=gainOf θ i := by
  fin_cases i <;> rfl

theorem skew_inverse (θ : Param) (i : Fin 7) : skew (inverse θ) i=skewOf θ i := by
  fin_cases i <;> rfl

theorem recovered_split (θ : Param) (hp : ParametersPositive θ) (i : Fin 7) :
    massOf θ (parentNode i)*fraction (inverse θ) i*Real.exp (skew (inverse θ) i)=massOf θ (childL i) ∧
    massOf θ (parentNode i)*fraction (inverse θ) i*Real.exp (-skew (inverse θ) i)=massOf θ (childR i) ∧
    massOf θ (parentNode i)*Real.exp (gain (inverse θ) i)*(fraction (inverse θ) i)^2=pivotOf θ i := by
  have h := ClockSplit.recover_split (massOf θ (childL i)) (massOf θ (childR i)) (pivotOf θ i)
    (massOf_positive θ hp _) (massOf_positive θ hp _) (pivotOf_positive θ hp i)
  dsimp only at h
  rw [massOf_conservation] at h
  simpa only [fraction,gain_inverse,skew_inverse,gainOf,skewOf] using h

theorem mass_inverse (θ : Param) (hp : ParametersPositive θ) (i : Fin 15) :
    mass (inverse θ) i=massOf θ i := by
  have href : 0 < (HighVariation.mass 0).real := Q2.real_pos_of_lower_pos _ (by decide +kernel)
  have h0 : mass (inverse θ) 0=massOf θ 0 := by
    change (HighVariation.mass 0).real*Real.exp (Real.log (massOf θ 0/(HighVariation.mass 0).real))=_
    rw [Real.exp_log (div_pos (massOf_positive θ hp 0) href)]
    field_simp
  have h1 : mass (inverse θ) 1=massOf θ 1 := by
    have h := (recovered_split θ hp 0).1
    have hm := mass_left (inverse θ) 0
    change mass (inverse θ) 1=mass (inverse θ) 0*fraction (inverse θ) 0*Real.exp (skew (inverse θ) 0) at hm
    rw [h0] at hm
    exact hm.trans h
  have h2 : mass (inverse θ) 2=massOf θ 2 := by
    have h := (recovered_split θ hp 0).2.1
    have hm := mass_right (inverse θ) 0
    change mass (inverse θ) 2=mass (inverse θ) 0*fraction (inverse θ) 0*Real.exp (-skew (inverse θ) 0) at hm
    rw [h0] at hm
    exact hm.trans h
  have h3 : mass (inverse θ) 3=massOf θ 3 := by
    have h := (recovered_split θ hp 1).1
    have hm := mass_left (inverse θ) 1
    change mass (inverse θ) 3=mass (inverse θ) 1*fraction (inverse θ) 1*Real.exp (skew (inverse θ) 1) at hm
    rw [h1] at hm
    exact hm.trans h
  have h4 : mass (inverse θ) 4=massOf θ 4 := by
    have h := (recovered_split θ hp 1).2.1
    have hm := mass_right (inverse θ) 1
    change mass (inverse θ) 4=mass (inverse θ) 1*fraction (inverse θ) 1*Real.exp (-skew (inverse θ) 1) at hm
    rw [h1] at hm
    exact hm.trans h
  have h5 : mass (inverse θ) 5=massOf θ 5 := by
    have h := (recovered_split θ hp 2).1
    have hm := mass_left (inverse θ) 2
    change mass (inverse θ) 5=mass (inverse θ) 2*fraction (inverse θ) 2*Real.exp (skew (inverse θ) 2) at hm
    rw [h2] at hm
    exact hm.trans h
  have h6 : mass (inverse θ) 6=massOf θ 6 := by
    have h := (recovered_split θ hp 2).2.1
    have hm := mass_right (inverse θ) 2
    change mass (inverse θ) 6=mass (inverse θ) 2*fraction (inverse θ) 2*Real.exp (-skew (inverse θ) 2) at hm
    rw [h2] at hm
    exact hm.trans h
  have h7 : mass (inverse θ) 7=massOf θ 7 := by
    have h := (recovered_split θ hp 3).1
    have hm := mass_left (inverse θ) 3
    change mass (inverse θ) 7=mass (inverse θ) 3*fraction (inverse θ) 3*Real.exp (skew (inverse θ) 3) at hm
    rw [h3] at hm
    exact hm.trans h
  have h8 : mass (inverse θ) 8=massOf θ 8 := by
    have h := (recovered_split θ hp 3).2.1
    have hm := mass_right (inverse θ) 3
    change mass (inverse θ) 8=mass (inverse θ) 3*fraction (inverse θ) 3*Real.exp (-skew (inverse θ) 3) at hm
    rw [h3] at hm
    exact hm.trans h
  have h9 : mass (inverse θ) 9=massOf θ 9 := by
    have h := (recovered_split θ hp 4).1
    have hm := mass_left (inverse θ) 4
    change mass (inverse θ) 9=mass (inverse θ) 4*fraction (inverse θ) 4*Real.exp (skew (inverse θ) 4) at hm
    rw [h4] at hm
    exact hm.trans h
  have h10 : mass (inverse θ) 10=massOf θ 10 := by
    have h := (recovered_split θ hp 4).2.1
    have hm := mass_right (inverse θ) 4
    change mass (inverse θ) 10=mass (inverse θ) 4*fraction (inverse θ) 4*Real.exp (-skew (inverse θ) 4) at hm
    rw [h4] at hm
    exact hm.trans h
  have h11 : mass (inverse θ) 11=massOf θ 11 := by
    have h := (recovered_split θ hp 5).1
    have hm := mass_left (inverse θ) 5
    change mass (inverse θ) 11=mass (inverse θ) 5*fraction (inverse θ) 5*Real.exp (skew (inverse θ) 5) at hm
    rw [h5] at hm
    exact hm.trans h
  have h12 : mass (inverse θ) 12=massOf θ 12 := by
    have h := (recovered_split θ hp 5).2.1
    have hm := mass_right (inverse θ) 5
    change mass (inverse θ) 12=mass (inverse θ) 5*fraction (inverse θ) 5*Real.exp (-skew (inverse θ) 5) at hm
    rw [h5] at hm
    exact hm.trans h
  have h13 : mass (inverse θ) 13=massOf θ 13 := by
    have h := (recovered_split θ hp 6).1
    have hm := mass_left (inverse θ) 6
    change mass (inverse θ) 13=mass (inverse θ) 6*fraction (inverse θ) 6*Real.exp (skew (inverse θ) 6) at hm
    rw [h6] at hm
    exact hm.trans h
  have h14 : mass (inverse θ) 14=massOf θ 14 := by
    have h := (recovered_split θ hp 6).2.1
    have hm := mass_right (inverse θ) 6
    change mass (inverse θ) 14=mass (inverse θ) 6*fraction (inverse θ) 6*Real.exp (-skew (inverse θ) 6) at hm
    rw [h6] at hm
    exact hm.trans h
  fin_cases i <;> assumption

theorem pivot_inverse (θ : Param) (hp : ParametersPositive θ) (i : Fin 7) :
    pivot (inverse θ) i=pivotOf θ i := by
  unfold pivot
  rw [mass_inverse θ hp]
  exact (recovered_split θ hp i).2.2

theorem parameters_inverse (θ : Param) (hp : ParametersPositive θ) : parameters (inverse θ)=θ := by
  have hu : θ 2 ≠ 0 := ne_of_gt (massOf_positive θ hp 4)
  ext i
  fin_cases i
  · change mass (inverse θ) 4/pivot (inverse θ) 0=θ 0
    rw [mass_inverse θ hp,pivot_inverse θ hp]
    change θ 2/(θ 2/θ 0)=θ 0
    field_simp
  · exact mass_inverse θ hp 3
  · exact mass_inverse θ hp 4
  · exact pivot_inverse θ hp 1
  · exact mass_inverse θ hp 5
  · exact mass_inverse θ hp 6
  · exact pivot_inverse θ hp 2
  · exact mass_inverse θ hp 7
  · exact pivot_inverse θ hp 3
  · exact mass_inverse θ hp 9
  · exact pivot_inverse θ hp 4
  · exact mass_inverse θ hp 11
  · exact pivot_inverse θ hp 5
  · exact mass_inverse θ hp 13
  · exact pivot_inverse θ hp 6
  · rfl

theorem massOf_continuousAt (θ : Param) (h0 : θ 0 ≠ 0) (i : Fin 15) :
    ContinuousAt (fun t => massOf t i) θ := by
  have hc (j : Fin 16) : ContinuousAt (fun t : Param => t j) θ := (continuous_apply j).continuousAt
  fin_cases i <;> dsimp [massOf,gap]
  all_goals first | exact hc _ | fun_prop (disch := assumption)

theorem pivotOf_continuousAt (θ : Param) (h0 : θ 0 ≠ 0) (i : Fin 7) :
    ContinuousAt (fun t => pivotOf t i) θ := by
  have hc (j : Fin 16) : ContinuousAt (fun t : Param => t j) θ := (continuous_apply j).continuousAt
  fin_cases i <;> dsimp [pivotOf]
  all_goals first | exact hc _ | fun_prop (disch := assumption)

theorem gainOf_continuousAt (θ : Param) (hp : ParametersPositive θ) (i : Fin 7) :
    ContinuousAt (fun t => gainOf t i) θ := by
  have hm := massOf_continuousAt θ (ne_of_gt hp.1)
  have hb := pivotOf_continuousAt θ (ne_of_gt hp.1)
  have hmp := massOf_positive θ hp
  have hbp := pivotOf_positive θ hp
  exact (((hb i).mul (hm _)).div ((hm _).mul (hm _))
    (mul_ne_zero (ne_of_gt (hmp _)) (ne_of_gt (hmp _)))).log
      (ne_of_gt (div_pos (mul_pos (hbp _) (hmp _)) (mul_pos (hmp _) (hmp _))))

theorem skewOf_continuousAt (θ : Param) (hp : ParametersPositive θ) (i : Fin 7) :
    ContinuousAt (fun t => skewOf t i) θ := by
  have hm := massOf_continuousAt θ (ne_of_gt hp.1)
  have hmp := massOf_positive θ hp
  exact (((hm _).div (hm _) (ne_of_gt (hmp _))).log
    (ne_of_gt (div_pos (hmp _) (hmp _)))).div_const 2

theorem inverse_continuousAt (θ : Param) (hp : ParametersPositive θ) : ContinuousAt inverse θ := by
  have hm := massOf_continuousAt θ (ne_of_gt hp.1)
  have hg := gainOf_continuousAt θ hp
  have hs := skewOf_continuousAt θ hp
  have href : 0 < (HighVariation.mass 0).real := Q2.real_pos_of_lower_pos _ (by decide +kernel)
  apply continuousAt_pi.mpr
  intro i
  fin_cases i <;> dsimp [inverse]
  all_goals first
    | exact ((hm 0).div_const _).log (ne_of_gt (div_pos (massOf_positive θ hp 0) href))
    | exact hg _
    | exact hs _
    | exact (continuous_apply _).continuousAt

theorem massOf_reference (i : Fin 15) : massOf HighParameters.reference i=(HighVariation.mass i).real := by
  have hq : rq=Real.sqrt 2-1 := by rw [rq,HighVariation.real_q,ClockSplit.q]
  fin_cases i <;> dsimp [massOf,gap,HighParameters.reference,HighVariation.mass]
  all_goals try simp only [hq]
  all_goals norm_num [Q2.real]
  all_goals nlinarith [Q2.sqrt_two_sq]

theorem pivotOf_reference (i : Fin 7) : pivotOf HighParameters.reference i=(HighVariation.pivot i).real := by
  have hq : rq=Real.sqrt 2-1 := by rw [rq,HighVariation.real_q,ClockSplit.q]
  fin_cases i <;> dsimp [pivotOf,HighParameters.reference,HighVariation.pivot]
  all_goals try simp only [hq]
  all_goals norm_num [Q2.real]
  all_goals nlinarith [Q2.sqrt_two_sq]

theorem reference_tree_relations : ∀ i : Fin 7,
    HighVariation.pivot i*HighVariation.mass (parentNode i) =
      HighVariation.mass (childL i)*HighVariation.mass (childR i) ∧
    HighVariation.mass (childL i)=HighVariation.mass (childR i) := by decide +kernel

theorem gainOf_reference (i : Fin 7) : gainOf HighParameters.reference i=0 := by
  have hl : 0 < (HighVariation.mass (childL i)).real := by
    rw [← massOf_reference]; exact massOf_positive _ reference_parameters_positive _
  have hr : 0 < (HighVariation.mass (childR i)).real := by
    rw [← massOf_reference]; exact massOf_positive _ reference_parameters_positive _
  have h := congrArg Q2.real (reference_tree_relations i).1
  simp only [Q2.real_mul] at h
  simp only [gainOf,pivotOf_reference,massOf_reference,h,
    div_self (ne_of_gt (mul_pos hl hr)),Real.log_one]

theorem skewOf_reference (i : Fin 7) : skewOf HighParameters.reference i=0 := by
  have hr : 0 < (HighVariation.mass (childR i)).real := by
    rw [← massOf_reference]; exact massOf_positive _ reference_parameters_positive _
  simp only [skewOf,massOf_reference,(reference_tree_relations i).2,
    div_self (ne_of_gt hr),Real.log_one,zero_div]

theorem inverse_reference : inverse HighParameters.reference=0 := by
  have href : 0 < (HighVariation.mass 0).real := Q2.real_pos_of_lower_pos _ (by decide +kernel)
  simp only [inverse,gainOf_reference,skewOf_reference,massOf_reference,
    div_self (ne_of_gt href),Real.log_one]
  ext i
  fin_cases i <;> rfl

/-- The gain bonus holds on a neighborhood in the original sixteen independent
parameters, not merely on an assumed image of the clock coordinates. -/
theorem uniform_parameter_gain_score_family : ∃ κ > 0, ∃ δ > 0, ∀ θ : Param,
    dist θ HighParameters.reference < δ →
    let σ := selectSign (gainOf θ)
    (∀ τ : Sign, ParametersPositive θ ∧ FiniteConditions θ (solution (signSeed κ τ) θ)) ∧
    (∑ i : Fin 7, (publishedVariation (gammaRow i)).real/D.real*gainOf θ i)+
      (κ/(2*D.real))*(∑ i : Fin 7, |gainOf θ i|) ≤ logScore (signSeed κ σ) θ := by
  obtain ⟨κ,hκ,r,hr,hest⟩ := uniform_gain_score_family
  have hn : ∀ᶠ θ in nhds HighParameters.reference, ‖inverse θ‖ < r := by
    have h := (inverse_continuousAt HighParameters.reference reference_parameters_positive).tendsto
    rw [inverse_reference] at h
    have hb : ∀ᶠ c : Coord in nhds 0, ‖c‖ < r :=
      Metric.eventually_nhds_iff.mpr ⟨r,hr,fun _ hx => by simpa using hx⟩
    exact h.eventually hb
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp (hn.and eventually_parameters_positive)
  refine ⟨κ,hκ,δ,hδ,fun θ hθ => ?_⟩
  have hp := (hh hθ).2
  have h := hest (inverse θ) (hh hθ).1
  have hg : gain (inverse θ)=gainOf θ := funext (gain_inverse θ)
  simpa only [baseScore,gainSize,score,parameters_inverse θ hp,gain_inverse,hg] using h

theorem uniform_parameter_gain_score : ∃ κ > 0, ∃ δ > 0, ∀ θ : Param,
    dist θ HighParameters.reference < δ →
    let σ := selectSign (gainOf θ)
    ParametersPositive θ ∧ FiniteConditions θ (solution (signSeed κ σ) θ) ∧
    (∑ i : Fin 7, (publishedVariation (gammaRow i)).real/D.real*gainOf θ i)+
      (κ/(2*D.real))*(∑ i : Fin 7, |gainOf θ i|) ≤ logScore (signSeed κ σ) θ := by
  obtain ⟨κ,hκ,δ,hδ,hf⟩ := uniform_parameter_gain_score_family
  refine ⟨κ,hκ,δ,hδ,fun θ hθ => ?_⟩
  have h := hf θ hθ
  exact ⟨(h.1 (selectSign (gainOf θ))).1,(h.1 (selectSign (gainOf θ))).2,h.2⟩

end
end SilverAudit.HighClockMap

