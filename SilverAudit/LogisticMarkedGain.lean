-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.LogisticCollarWeights

namespace SilverAudit.Transport
open Bands
noncomputable section
set_option maxHeartbeats 7500000

theorem finite_range_prefix (J j : ℕ) (f : ℕ → ℝ) (hj : j ≤ J+1) :
    (∑ i ∈ Finset.range (J+1),if i<j then f i else 0)=∑ i ∈ Finset.range j,f i := by
  classical
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_range]
  omega

theorem logistic_collar_coefficients (J : ℕ) (s τ0 ell : ℝ) (hJ : 1 ≤ J)
    (hs : 0 ≤ s) (hell : 0 ≤ ell) (hsmall : Real.exp (s*ell)-1 ≤ (1/4:ℝ)) :
    let mid := (τ0+(τ0+J*ell))/2
    let F := logisticCollarCDF s τ0 ell mid
    let rem := Real.exp (-s*((J:ℝ)*ell/2-ell))
    ∀ i ∈ Finset.range (J+1),collarProbability J F i-
      (1/4:ℝ)*(∑ j ∈ Finset.range (J+1),if i<j then collarProbability J F j else 0) ≤ rem := by
  dsimp only
  let mid := (τ0+(τ0+J*ell))/2
  let F := logisticCollarCDF s τ0 ell mid
  let rem := Real.exp (-s*((J:ℝ)*ell/2-ell))
  have hprob : ∀ j,0 ≤ collarProbability J F j :=
    collarProbability_nonneg J F (logisticCollarCDF_bounds _ _ _ _) (logisticCollarCDF_monotone _ _ _ _ hs hell)
  obtain ⟨hfirst,hlast⟩ := logistic_collar_endpoint_bounds J s τ0 ell hJ hs hell
  intro i hi
  have htail : 0 ≤ ∑ j ∈ Finset.range (J+1),if i<j then collarProbability J F j else 0 := by
    apply Finset.sum_nonneg
    intro j hj
    split_ifs <;> first | exact hprob j | exact le_rfl
  by_cases hi0 : i=0
  · subst i
    linarith only [hfirst,htail]
  · by_cases hiJ : i=J
    · subst i
      linarith only [hlast,htail]
    · have hh := logistic_collar_interior_coefficient J s τ0 ell mid (1/4) hs hell hsmall i
        (by omega) (by have hh := Finset.mem_range.mp hi; omega)
      exact hh.trans (Real.exp_nonneg _)

/-- Source marked-gain estimate for the exact finite logistic probabilities.
All cancellation follows from the proved actual collar conclusion. -/
theorem logistic_marked_gain (T : ScheduleTree) (A : Finset (List Bool))
    (B Λ η l r L u W c0 κ0 κ1 ell C s : ℝ)
    (hNC : NeighborhoodConclusion T A B Λ η l r L u W c0 κ0 κ1 ell C)
    (hs : 0 ≤ s) (hell : 0 ≤ ell) (hJ : 1 ≤ collarCount κ0 κ1 ell u)
    (hsmall : Real.exp (s*ell)-1 ≤ (1/4:ℝ)) :
    let V := T.effectiveOpenBand B l r
    let Bad := transportExcluded T A B Λ η l r L
    let distance := bandDistance T V Bad B
    let J := collarCount κ0 κ1 ell u
    let τ0 := κ0*Real.log u
    let τ := fun j : ℕ => τ0+j*ell
    let mid := (τ0+(τ0+J*ell))/2
    let F := logisticCollarCDF s τ0 ell mid
    let p := collarProbability J F
    let H := collarMask J p τ distance
    let rem := Real.exp (-s*((J:ℝ)*ell/2-ell))
    (∀ v,0 ≤ H v ∧ H v ≤ 1) ∧
      (∑ v ∈ V,(1-H v)*T.effectiveWeight B v*T.splitGain v B Λ) ≤ C*W*(u^(-c0)+rem) := by
  classical
  dsimp only
  let V := T.effectiveOpenBand B l r
  let Bad := transportExcluded T A B Λ η l r L
  let distance := bandDistance T V Bad B
  let J := collarCount κ0 κ1 ell u
  let τ0 := κ0*Real.log u
  let τ := fun j : ℕ => τ0+j*ell
  let mid := (τ0+(τ0+J*ell))/2
  let F := logisticCollarCDF s τ0 ell mid
  let p := collarProbability J F
  let H := collarMask J p τ distance
  let rem := Real.exp (-s*((J:ℝ)*ell/2-ell))
  have hprob : ∀ j,0 ≤ p j := collarProbability_nonneg J F
    (logisticCollarCDF_bounds _ _ _ _) (logisticCollarCDF_monotone _ _ _ _ hs hell)
  have hpsum : (∑ j ∈ Finset.range (J+1),p j)=1 := collarProbability_sum J F
  refine ⟨fun v => ⟨collarMask_nonneg J p τ distance (fun j hj => hprob j) v,
    collarMask_le_one J p τ distance (fun j hj => hprob j) hpsum v⟩,?_⟩
  obtain ⟨budget,hbn,hbs,hbi⟩ := hNC
  have hc := weighted_collar_bound V J p τ budget distance
    (fun v => T.effectiveWeight B v*T.splitGain v B Λ) (1/4) (C*W*u^(-c0)) rem
    (fun j hj => hprob j) hpsum (fun j hj => hbn j)
    (fun j hj => by
      rw [finite_range_prefix J j budget (by have hh := Finset.mem_range.mp hj; omega)]
      exact hbi j (by have hh := Finset.mem_range.mp hj; omega))
    (logistic_collar_coefficients J s τ0 ell hJ hs hell hsmall)
  have hscale := mul_le_mul_of_nonneg_left hbs (Real.exp_nonneg (-s*((J:ℝ)*ell/2-ell)))
  change _ ≤ C*W*(u^(-c0)+rem)
  simp only [← mul_assoc] at hc
  nlinarith only [hc,hscale]

end
end SilverAudit.Transport
