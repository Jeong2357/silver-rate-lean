-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.HighShift

namespace SilverAudit.HighNeighborhood
open HighParameters HighAffine Matrix
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 0

def upperMargin (θ : Param) (ξ : Coordinates) (ε : ℝ) (i : Fin 7) : ℝ :=
  3/7-((rq+ε)*H2 θ/rq)*inner ξ Y (gradient θ i.castSucc)
def firstCoefficient (θ : Param) (ξ : Coordinates) : ℝ :=
  (11*rq/(10*H2 θ))*|inner ξ Y (gradient θ 0)|
def firstMargin (θ : Param) (ξ : Coordinates) (ν : ℝ) : ℝ :=
  plane θ ξ 0 (endpoint θ 0 0)-ν*firstCoefficient θ ξ
def AuxGood (θ : Param) (ξ : Coordinates) (ε ν : ℝ) : Prop :=
  (∀ i : Fin 7, 0 < upperMargin θ ξ ε i) ∧ 0 < firstMargin θ ξ ν

theorem auxGood_zero (θ : Param) (ξ : Coordinates)
    (hp : ParametersPositive θ) (hs : StrictGood θ ξ) : AuxGood θ ξ 0 0 := by
  refine ⟨fun i => ?_,?_⟩
  · have h := hs (.inl (i,1))
    change 0 < 3/(7*H2 θ)-inner ξ Y (gradient θ i.castSucc) at h
    have hH : 0 < H2 θ := hp.2.2.2.1
    have hq : rq ≠ 0 := ne_of_gt rq_positive
    have he : upperMargin θ ξ 0 i=H2 θ*(3/(7*H2 θ)-inner ξ Y (gradient θ i.castSucc)) := by
      unfold upperMargin
      field_simp
      ring
    rw [he]
    exact mul_pos hH h
  · have h := hs (.inr (.inl ⟨(0,0,0),by decide⟩))
    change 0 < plane θ ξ 0 (endpoint θ 0 0) at h
    simpa only [firstMargin,zero_mul,sub_zero] using h

abbrev AuxPoint := (Param × Coordinates) × (ℝ × ℝ)

theorem continuousAt_upperMargin (p : AuxPoint) (hp : Regular p.1.1) (i : Fin 7) :
    ContinuousAt (fun q : AuxPoint => upperMargin q.1.1 q.1.2 q.2.1 i) p := by
  have h0 := hp.1
  have h5 := hp.2.1
  have hq : rq ≠ 0 := ne_of_gt rq_positive
  have hH : ContinuousAt (fun q : AuxPoint => H2 q.1.1) p := by unfold H2; fun_prop
  unfold upperMargin
  fun_prop (disch := assumption)

theorem continuousAt_firstMargin (p : AuxPoint) (hp : Regular p.1.1) :
    ContinuousAt (fun q : AuxPoint => firstMargin q.1.1 q.1.2 q.2.2) p := by
  have h0 := hp.1
  have h5 := hp.2.1
  have hH : ContinuousAt (fun q : AuxPoint => H2 q.1.1) p := by unfold H2; fun_prop
  have hO : ContinuousAt (fun q : AuxPoint => offset q.1.2 0) p :=
    (continuous_offset 0).continuousAt.comp (continuousAt_snd.comp continuousAt_fst)
  have hn : 10*H2 p.1.1 ≠ 0 := mul_ne_zero (by norm_num) hp.2.2.2
  unfold firstMargin firstCoefficient plane
  fun_prop (disch := assumption)

theorem eventually_AuxGood (p : AuxPoint) (hp : Regular p.1.1)
    (ha : AuxGood p.1.1 p.1.2 p.2.1 p.2.2) :
    ∀ᶠ q in nhds p, AuxGood q.1.1 q.1.2 q.2.1 q.2.2 := by
  have hu : ∀ᶠ q in nhds p, ∀ i : Fin 7, 0 < upperMargin q.1.1 q.1.2 q.2.1 i := by
    apply Filter.eventually_all.mpr
    intro i
    exact (continuousAt_upperMargin p hp i).tendsto.eventually (isOpen_Ioi.mem_nhds (ha.1 i))
  exact hu.and ((continuousAt_firstMargin p hp).tendsto.eventually (isOpen_Ioi.mem_nhds ha.2))

theorem upper_bound_of_auxGood (θ : Param) (ξ : Coordinates) (ε ν β : ℝ)
    (hp : ParametersPositive θ) (hf : AffineConditions θ ξ) (ha : AuxGood θ ξ ε ν)
    (hβ : 0 ≤ β) (hmax : β ≤ rq+ε) (i : Fin 8) :
    (β*H2 θ/rq)*inner ξ Y (gradient θ i) ≤ 3/7 := by
  have hH : 0 < H2 θ := hp.2.2.2.1
  by_cases hi : i=7
  · subst i
    have he : inner ξ Y (gradient θ 7)=-(rq/θ 5) := by
      change inner ξ Y (fun j => -(rq/θ 5)*Y j)=_
      rw [inner_smul_right,hf.2.2.1,mul_one]
    rw [he]
    have hc : 0 ≤ β*H2 θ/rq := div_nonneg (mul_nonneg hβ hH.le) rq_positive.le
    have hd : 0 ≤ rq/θ 5 := div_nonneg rq_positive.le hp.2.1.le
    have h := mul_nonpos_of_nonneg_of_nonpos hc (neg_nonpos.mpr hd)
    linarith
  · have hit : i.val < 7 := by have := i.isLt; by_contra hh; have : i=7 := Fin.ext (by omega); contradiction
    let j : Fin 7 := ⟨i.val,hit⟩
    have hj : j.castSucc=i := rfl
    have hm := ha.1 j
    simp only [upperMargin,hj] at hm
    by_cases hg : 0 ≤ inner ξ Y (gradient θ i)
    · have hmul := mul_le_mul_of_nonneg_right hmax (mul_nonneg (div_nonneg hH.le rq_positive.le) hg)
      have he (b : ℝ) : b*(H2 θ/rq*inner ξ Y (gradient θ i)) =
          (b*H2 θ/rq)*inner ξ Y (gradient θ i) := by ring
      simp only [he] at hmul
      linarith
    · have hc : 0 ≤ β*H2 θ/rq := div_nonneg (mul_nonneg hβ hH.le) rq_positive.le
      have h := mul_nonpos_of_nonneg_of_nonpos hc (le_of_not_ge hg)
      linarith

theorem first_bound_of_auxGood (θ : Param) (ξ : Coordinates) (ε ν ν' : ℝ)
    (hp : ParametersPositive θ) (ha : AuxGood θ ξ ε ν) (hν : ν' ≤ ν) :
    ν'*firstCoefficient θ ξ ≤ plane θ ξ 0 (endpoint θ 0 0) := by
  have hc : 0 ≤ firstCoefficient θ ξ := by
    unfold firstCoefficient
    exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) rq_positive.le)
      (mul_nonneg (by norm_num) hp.2.2.2.1.le)) (abs_nonneg _)
  have hm := mul_le_mul_of_nonneg_right hν hc
  have hh := ha.2
  unfold firstMargin at hh
  linarith

theorem eventually_aux_solution (seed : Coordinates) (hseed : realA *ᵥ seed=rhs)
    (hs : StrictGood HighParameters.reference seed) :
    ∀ᶠ p : Param × (ℝ × ℝ) in nhds (HighParameters.reference,(0,0)),
      AuxGood p.1 (solution seed p.1) p.2.1 p.2.2 := by
  have hsol : ContinuousAt (fun p : Param × (ℝ × ℝ) => solution seed p.1)
      (HighParameters.reference,(0,0)) :=
    (continuous_solution_reference seed).comp (f := fun p : Param × (ℝ × ℝ) => p.1)
      (x := (HighParameters.reference,(0,0))) continuousAt_fst
  have hc : ContinuousAt (fun p : Param × (ℝ × ℝ) => ((p.1,solution seed p.1),p.2))
      (HighParameters.reference,(0,0)) := (continuousAt_fst.prodMk hsol).prodMk continuousAt_snd
  have ht := hc.tendsto
  simp only [solution_reference seed hseed] at ht
  exact ht.eventually (eventually_AuxGood ((HighParameters.reference,seed),(0,0)) reference_regular
    (auxGood_zero _ _ reference_parameters_positive hs))

/-- One common choice of constants controls the gain bonus, the extra distance
caused by negative steps, and both directions of suffix interpolation. -/
theorem uniform_signed_finite_family : ∃ κ > 0, ∃ δ > 0, ∃ ε > 0, ∃ cneg > 0,
    ∀ θ : Param, dist θ HighParameters.reference < δ →
    (∀ σ : Sign, ParametersPositive θ ∧ FiniteConditions θ (solution (signSeed κ σ) θ) ∧
      AuxGood θ (solution (signSeed κ σ) θ) ε cneg ∧
      ∀ η : ℝ, 0 ≤ η → η ≤ cneg*(rq+ε) → ShiftGood θ (solution (signSeed κ σ) θ) η) ∧
    let σ := selectSign (HighClockMap.gainOf θ)
    (∑ i : Fin 7, (HighVariation.publishedVariation (HighVariation.gammaRow i)).real/D.real*
      HighClockMap.gainOf θ i)+(κ/(2*D.real))*(∑ i : Fin 7, |HighClockMap.gainOf θ i|) ≤
      logScore (signSeed κ σ) θ := by
  obtain ⟨κ,hκ,r,hr,hfam⟩ := uniform_gain_shift_family
  have hs (σ : Sign) : StrictGood HighParameters.reference (signSeed κ σ) := by
    have h := ((hfam HighParameters.reference 0 (by simpa using hr) (by simpa using hr)).1 σ).2.1.2.2.1
    have he : solution (signSeed κ σ) HighParameters.reference=signSeed κ σ :=
      solution_reference _ (perturb_feasible _)
    simpa only [he] using h
  have hall : ∀ᶠ p : Param × (ℝ × ℝ) in nhds (HighParameters.reference,(0,0)),
      ∀ σ : Sign, AuxGood p.1 (solution (signSeed κ σ) p.1) p.2.1 p.2.2 := by
    apply Filter.eventually_all.mpr
    intro σ
    exact eventually_aux_solution _ (perturb_feasible _) (hs σ)
  obtain ⟨t,ht,haux⟩ := Metric.eventually_nhds_iff.mp hall
  let ε := t/2
  have hε : 0 < ε := by dsimp [ε]; positivity
  let B := rq+ε
  have hB : 0 < B := add_pos rq_positive hε
  let cneg := min (t/2) (r/(2*B))
  have hneg : 0 < cneg := lt_min (by positivity) (by positivity)
  let δ := min r t/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨κ,hκ,δ,hδ,ε,hε,cneg,hneg,fun θ hθ => ?_⟩
  have hθr : dist θ HighParameters.reference < r := by
    have hm := min_le_left r t
    dsimp [δ] at hθ
    linarith
  have hθt : dist θ HighParameters.reference < t := by
    have hm := min_le_right r t
    dsimp [δ] at hθ
    linarith
  have hdist : dist (θ,(ε,cneg)) (HighParameters.reference,(0,0)) < t := by
    simp only [Prod.dist_eq,dist_zero_right,Real.norm_eq_abs,max_lt_iff]
    refine ⟨hθt,?_,?_⟩
    · rw [abs_of_pos hε]
      dsimp [ε]
      linarith
    · rw [abs_of_pos hneg]
      exact (min_le_left _ _).trans_lt (by linarith : t/2 < t)
  have hbase := hfam θ 0 hθr (by simpa using hr)
  refine ⟨fun σ => ⟨(hbase.1 σ).1,(hbase.1 σ).2.1,haux hdist σ,fun η hη hηb => ?_⟩,hbase.2⟩
  have hm := mul_le_mul_of_nonneg_right (show cneg ≤ r/(2*B) from min_le_right _ _) hB.le
  have he : r/(2*B)*B=r/2 := by field_simp
  rw [he] at hm
  have hηr : |η| < r := by rw [abs_of_nonneg hη]; change η ≤ cneg*B at hηb; linarith
  exact ((hfam θ η hθr hηr).1 σ).2.2

end
end SilverAudit.HighNeighborhood
