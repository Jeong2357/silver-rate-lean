-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighClockInverse

namespace SilverAudit.HighNeighborhood
open HighParameters HighAffine Matrix
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 0

def shifted (θ : Param) (η : ℝ) (i : Fin 8) : Vector := fun j =>
  endpoint θ i 0 j+η*gradient θ i j

def shiftedResidual (θ : Param) (ξ : Coordinates) (η : ℝ) (i : Fin 8) : Fin 12 → ℝ :=
  let z := shifted θ η i
  let pi := plane θ ξ i z
  ![pi,pi-plane θ ξ 0 z,pi-plane θ ξ 1 z,pi-plane θ ξ 2 z,pi-plane θ ξ 3 z,
    pi-plane θ ξ 4 z,pi-plane θ ξ 5 z,pi-plane θ ξ 6 z,pi-plane θ ξ 7 z,
    -inner ξ Y z,inner ξ (position θ 0) z,pi-3*inner ξ (position θ 0) z/(7*H1 θ)]

def shiftedSuffix (θ : Param) (ξ : Coordinates) (η : ℝ) (i : Fin 8) : ℝ :=
  plane θ ξ i (shifted θ η i)+inner ξ Y (shifted θ η i)/(12*rq*rq*H2 θ)

theorem shifted_zero (θ : Param) (i : Fin 8) : shifted θ 0 i=endpoint θ i 0 := by
  ext j
  simp [shifted]

theorem shiftedResidual_zero (θ : Param) (ξ : Coordinates) (i : Fin 8) (j : Fin 12) :
    shiftedResidual θ ξ 0 i j=endpointResidual θ ξ i 0 j := by
  simp only [shiftedResidual,shifted_zero,endpointResidual]

theorem shiftedSuffix_zero (θ : Param) (ξ : Coordinates) (i : Fin 8) :
    shiftedSuffix θ ξ 0 i=suffixResidual θ ξ i 0 := by
  simp only [shiftedSuffix,shifted_zero,suffixResidual]

abbrev ShiftPoint := (Param × Coordinates) × ℝ

@[fun_prop] theorem continuousAt_shifted (p : ShiftPoint)
    (h0 : p.1.1 0 ≠ 0) (h5 : p.1.1 5 ≠ 0) (i j : Fin 8) :
    ContinuousAt (fun q : ShiftPoint => shifted q.1.1 q.2 i j) p := by
  exact ((continuousAt_endpoint_joint p.1 h0 h5 i 0 j).comp continuousAt_fst).add
    (continuousAt_snd.mul ((continuousAt_gradient_joint p.1 h5 i j).comp continuousAt_fst))

theorem continuousAt_shiftedResidual (p : ShiftPoint) (hp : Regular p.1.1)
    (i : Fin 8) (j : Fin 12) :
    ContinuousAt (fun q : ShiftPoint => shiftedResidual q.1.1 q.1.2 q.2 i j) p := by
  obtain ⟨h0,h5,h1,h2⟩ := hp
  have hξ : ContinuousAt (fun q : ShiftPoint => q.1.2) p := continuousAt_snd.comp continuousAt_fst
  have hz := continuousAt_shifted p h0 h5 i
  have hg (j k : Fin 8) := (continuousAt_gradient_joint p.1 h5 j k).comp
    (show ContinuousAt (fun q : ShiftPoint => q.1) p from continuousAt_fst)
  have hx (j : Fin 8) := (continuousAt_position_joint p.1 h0 h5 0 j).comp
    (show ContinuousAt (fun q : ShiftPoint => q.1) p from continuousAt_fst)
  have hpi (j : Fin 8) : ContinuousAt (fun q : ShiftPoint => plane q.1.1 q.1.2 j (shifted q.1.1 q.2 i)) p :=
    (continuousAt_inner hξ (hg j) hz).sub ((continuous_offset j).continuousAt.comp hξ)
  have hY := continuousAt_inner hξ (fun j => continuousAt_const (y := Y j)) hz
  have hX := continuousAt_inner hξ hx hz
  have hH : ContinuousAt (fun q : ShiftPoint => H1 q.1.1) p := by unfold H1; fun_prop
  have hn : 7*H1 p.1.1 ≠ 0 := mul_ne_zero (by norm_num) h1
  fin_cases j
  · exact hpi i
  · exact (hpi i).sub (hpi 0)
  · exact (hpi i).sub (hpi 1)
  · exact (hpi i).sub (hpi 2)
  · exact (hpi i).sub (hpi 3)
  · exact (hpi i).sub (hpi 4)
  · exact (hpi i).sub (hpi 5)
  · exact (hpi i).sub (hpi 6)
  · exact (hpi i).sub (hpi 7)
  · exact hY.neg
  · exact hX
  · exact (hpi i).sub ((continuousAt_const.mul hX).div (continuousAt_const.mul hH) hn)

theorem continuousAt_shiftedSuffix (p : ShiftPoint) (hp : Regular p.1.1) (i : Fin 8) :
    ContinuousAt (fun q : ShiftPoint => shiftedSuffix q.1.1 q.1.2 q.2 i) p := by
  obtain ⟨h0,h5,h1,h2⟩ := hp
  have hξ : ContinuousAt (fun q : ShiftPoint => q.1.2) p := continuousAt_snd.comp continuousAt_fst
  have hz := continuousAt_shifted p h0 h5 i
  have hg (j : Fin 8) := (continuousAt_gradient_joint p.1 h5 i j).comp
    (show ContinuousAt (fun q : ShiftPoint => q.1) p from continuousAt_fst)
  have hpi : ContinuousAt (fun q : ShiftPoint => plane q.1.1 q.1.2 i (shifted q.1.1 q.2 i)) p :=
    (continuousAt_inner hξ hg hz).sub ((continuous_offset i).continuousAt.comp hξ)
  have hY := continuousAt_inner hξ (fun j => continuousAt_const (y := Y j)) hz
  have hH : ContinuousAt (fun q : ShiftPoint => H2 q.1.1) p := by unfold H2; fun_prop
  have hq : rq ≠ 0 := ne_of_gt rq_positive
  have hn : 12*rq*rq*H2 p.1.1 ≠ 0 := by positivity
  exact hpi.add (hY.div (continuousAt_const.mul hH) hn)

abbrev StrictShiftEndpoint := {t : Fin 8 × Fin 12 // High.structuralZero t.1 0 t.2=false}
abbrev ShiftIndex := StrictShiftEndpoint ⊕ Fin 8
def shiftResidual (θ : Param) (ξ : Coordinates) (η : ℝ) : ShiftIndex → ℝ
  | .inl t => shiftedResidual θ ξ η t.val.1 t.val.2
  | .inr i => shiftedSuffix θ ξ η i
def ShiftGood (θ : Param) (ξ : Coordinates) (η : ℝ) : Prop := ∀ i, 0 < shiftResidual θ ξ η i

theorem StrictGood_implies_ShiftGood (θ : Param) (ξ : Coordinates) (hs : StrictGood θ ξ) :
    ShiftGood θ ξ 0 := by
  intro i
  rcases i with t | i
  · change 0 < shiftedResidual θ ξ 0 t.val.1 t.val.2
    rw [shiftedResidual_zero]
    exact hs (.inr (.inl ⟨(t.val.1,0,t.val.2),t.property⟩))
  · rw [shiftResidual,shiftedSuffix_zero]
    exact hs (.inr (.inr ⟨(i,0),by intro h; have := congrArg Prod.snd h; norm_num at this⟩))

theorem eventually_ShiftGood (p : ShiftPoint) (hp : Regular p.1.1)
    (hs : ShiftGood p.1.1 p.1.2 p.2) :
    ∀ᶠ q in nhds p, ShiftGood q.1.1 q.1.2 q.2 := by
  apply Filter.eventually_all.mpr
  intro i
  have hc : ContinuousAt (fun q : ShiftPoint => shiftResidual q.1.1 q.1.2 q.2 i) p := by
    rcases i with t | i
    · exact continuousAt_shiftedResidual p hp t.val.1 t.val.2
    · exact continuousAt_shiftedSuffix p hp i
  exact hc.tendsto.eventually (isOpen_Ioi.mem_nhds (hs i))

theorem shifted_structural_cases : ∀ (i : Fin 8) (j : Fin 12),
    High.structuralZero i 0 j=true → j.val=i.val+1 ∨ (i=0 ∧ j=9) ∨ (i=7 ∧ j=10) := by
  decide +kernel

theorem shifted_self (θ : Param) (ξ : Coordinates) (η : ℝ) (i : Fin 8) :
    shiftedResidual θ ξ η i (comparisonIndex i)=0 := by
  fin_cases i <;> simp [shiftedResidual,comparisonIndex]

theorem shifted_target_boundary (θ : Param) (ξ : Coordinates) (η : ℝ)
    (ha : AffineConditions θ ξ) : shiftedResidual θ ξ η 7 10=0 := by
  have hg : inner ξ (position θ 0) (gradient θ 7)=0 := by
    change inner ξ (position θ 0) (fun j => -(rq/θ 5)*Y j)=0
    rw [inner_smul_right,ha.2.2.2,mul_zero]
  have hz : inner ξ (position θ 0) (endpoint θ 7 0)=0 := target_boundary θ ξ ha
  change inner ξ (position θ 0) (fun j => endpoint θ 7 0 j+η*gradient θ 7 j)=0
  simp only [inner,mul_add,Finset.sum_add_distrib] at hz hg ⊢
  have he : (∑ i, ∑ j, position θ 0 i*gramOf ξ i j*(η*gradient θ 7 j)) =
      η*(∑ i, ∑ j, position θ 0 i*gramOf ξ i j*gradient θ 7 j) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hz,he,hg,mul_zero,add_zero]

theorem shifted_nonnegative (θ : Param) (ξ : Coordinates) (η : ℝ)
    (ha : AffineConditions θ ξ) (hs : ShiftGood θ ξ η)
    (i : Fin 8) (j : Fin 12) (hex : ¬(i=0 ∧ j=9)) : 0 ≤ shiftedResidual θ ξ η i j := by
  by_cases h : High.structuralZero i 0 j=false
  · exact (hs (.inl ⟨(i,j),h⟩)).le
  · have ht : High.structuralZero i 0 j=true := by cases he : High.structuralZero i 0 j <;> simp_all
    rcases shifted_structural_cases i j ht with hj | hbad | ⟨rfl,rfl⟩
    · have he : j=comparisonIndex i := Fin.ext hj
      rw [he,shifted_self]
    · exact False.elim (hex hbad)
    · rw [shifted_target_boundary θ ξ η ha]

theorem eventually_shift_solution (seed : Coordinates) (hseed : HighAffine.realA *ᵥ seed=rhs)
    (hs : StrictGood HighParameters.reference seed) :
    ∀ᶠ p : Param × ℝ in nhds (HighParameters.reference,0),
      ShiftGood p.1 (solution seed p.1) p.2 := by
  have hsol : ContinuousAt (fun p : Param × ℝ => solution seed p.1) (HighParameters.reference,0) :=
    (continuous_solution_reference seed).comp (f := fun p : Param × ℝ => p.1)
      (x := (HighParameters.reference,0)) continuousAt_fst
  have hc : ContinuousAt (fun p : Param × ℝ => ((p.1,solution seed p.1),p.2))
      (HighParameters.reference,0) :=
    (continuousAt_fst.prodMk hsol).prodMk continuousAt_snd
  have ht := hc.tendsto
  simp only [solution_reference seed hseed] at ht
  exact ht.eventually (eventually_ShiftGood ((HighParameters.reference,seed),0) reference_regular
    (StrictGood_implies_ShiftGood _ _ hs))

theorem uniform_gain_shift_family : ∃ κ > 0, ∃ δ > 0, ∀ (θ : Param) (η : ℝ),
    dist θ HighParameters.reference < δ → |η| < δ →
    (∀ σ : Sign, ParametersPositive θ ∧ FiniteConditions θ (solution (signSeed κ σ) θ) ∧
      ShiftGood θ (solution (signSeed κ σ) θ) η) ∧
    let σ := selectSign (HighClockMap.gainOf θ)
    (∑ i : Fin 7, (HighVariation.publishedVariation (HighVariation.gammaRow i)).real/D.real*
      HighClockMap.gainOf θ i)+(κ/(2*D.real))*(∑ i : Fin 7, |HighClockMap.gainOf θ i|) ≤
      logScore (signSeed κ σ) θ := by
  obtain ⟨κ,hκ,r,hr,hfam⟩ := HighClockMap.uniform_parameter_gain_score_family
  have hs (σ : Sign) : StrictGood HighParameters.reference (signSeed κ σ) := by
    have h := ((hfam HighParameters.reference (by simpa using hr)).1 σ).2.2.2.1
    have he : solution (signSeed κ σ) HighParameters.reference=signSeed κ σ :=
      solution_reference _ (perturb_feasible _)
    simpa only [he] using h
  have hall : ∀ᶠ p : Param × ℝ in nhds (HighParameters.reference,0),
      ∀ σ : Sign, ShiftGood p.1 (solution (signSeed κ σ) p.1) p.2 := by
    apply Filter.eventually_all.mpr
    intro σ
    exact eventually_shift_solution _ (perturb_feasible _) (hs σ)
  obtain ⟨ε,hε,hh⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨κ,hκ,min r ε,lt_min hr hε,fun θ η hθ hη => ?_⟩
  have hf := hfam θ (hθ.trans_le (min_le_left _ _))
  have hd : dist (θ,η) (HighParameters.reference,0) < ε := by
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨hθ.trans_le (min_le_right _ _),by simpa using hη.trans_le (min_le_right r ε)⟩
  exact ⟨fun σ => ⟨(hf.1 σ).1,(hf.1 σ).2,hh hd σ⟩,hf.2⟩

end
end SilverAudit.HighNeighborhood
