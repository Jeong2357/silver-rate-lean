-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.LogisticMarkedGain

namespace SilverAudit.Transport
open Bands
noncomputable section
set_option maxHeartbeats 7500000

theorem collarMask_zero_below (J : ℕ) (p τ : ℕ → ℝ) (distance : List Bool → ℝ)
    (hτ : Monotone τ) (v : List Bool) (hv : distance v ≤ τ 0) : collarMask J p τ distance v=0 := by
  apply Finset.sum_eq_zero
  intro j hj
  exact if_neg (not_lt.mpr (hv.trans (hτ (Nat.zero_le _))))

theorem collarMask_positive_distance (J : ℕ) (p τ : ℕ → ℝ) (distance : List Bool → ℝ)
    (hτ : Monotone τ) (v : List Bool) (hv : 0<collarMask J p τ distance v) : τ 0<distance v := by
  by_contra hn
  have hh := collarMask_zero_below J p τ distance hτ v (le_of_not_gt hn)
  linarith only [hv,hh]

theorem outside_transport_selected (T : ScheduleTree) (A : Finset (List Bool)) (B Λ η l r L : ℝ)
    (v : List Bool) (hv : v ∈ T.effectiveOpenBand B l r\transportExcluded T A B Λ η l r L) : v ∈ A := by
  obtain ⟨hvV,hnot⟩ := Finset.mem_sdiff.mp hv
  by_contra hn
  exact hnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvV,hn⟩))))))

def logisticTransportMask (T : ScheduleTree) (A : Finset (List Bool))
    (B Λ η l r L u κ0 κ1 ell s : ℝ) : List Bool → ℝ :=
  let V := T.effectiveOpenBand B l r
  let Bad := transportExcluded T A B Λ η l r L
  let distance := bandDistance T V Bad B
  let J := collarCount κ0 κ1 ell u
  let τ0 := κ0*Real.log u
  let τ := fun j : ℕ => τ0+j*ell
  let mid := (τ0+(τ0+J*ell))/2
  let F := logisticCollarCDF s τ0 ell mid
  collarMask J (collarProbability J F) τ distance

theorem logisticTransportMask_bounds (T : ScheduleTree) (A : Finset (List Bool))
    (B Λ η l r L u κ0 κ1 ell s : ℝ) (hs : 0 ≤ s) (hell : 0 ≤ ell) (v : List Bool) :
    0 ≤ logisticTransportMask T A B Λ η l r L u κ0 κ1 ell s v ∧
      logisticTransportMask T A B Λ η l r L u κ0 κ1 ell s v ≤ 1 := by
  let J := collarCount κ0 κ1 ell u
  let F := logisticCollarCDF s (κ0*Real.log u) ell
    ((κ0*Real.log u+(κ0*Real.log u+J*ell))/2)
  have hp : ∀ j ∈ Finset.range (J+1),0 ≤ collarProbability J F j := fun j hj =>
    collarProbability_nonneg J F (logisticCollarCDF_bounds _ _ _ _) (logisticCollarCDF_monotone _ _ _ _ hs hell) j
  exact ⟨collarMask_nonneg _ _ _ _ hp _,collarMask_le_one _ _ _ _ hp (collarProbability_sum J F) _⟩

theorem logisticTransportMask_positive (T : ScheduleTree) (A : Finset (List Bool))
    (B Λ η l r L u κ0 κ1 ell s : ℝ) (hell : 0 ≤ ell) (v : List Bool)
    (hv : 0<logisticTransportMask T A B Λ η l r L u κ0 κ1 ell s v) :
    κ0*Real.log u<bandDistance T (T.effectiveOpenBand B l r) (transportExcluded T A B Λ η l r L) B v := by
  have hmono : Monotone (fun j : ℕ => κ0*Real.log u+j*ell) := by
    intro i j hij
    have hh := mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ j by exact_mod_cast hij) hell
    linarith only [hh]
  have hh := collarMask_positive_distance _ _ _ _ hmono v hv
  simpa only [Nat.cast_zero,zero_mul,add_zero] using hh

theorem logisticTransportMask_selected (T : ScheduleTree) (A : Finset (List Bool))
    (B Λ η l r L u κ0 κ1 ell s : ℝ) (hell : 0 ≤ ell) (hτ0 : 0 ≤ κ0*Real.log u)
    (v : List Bool) (hvV : v ∈ T.effectiveOpenBand B l r)
    (hv : 0<logisticTransportMask T A B Λ η l r L u κ0 κ1 ell s v) : v ∈ A := by
  have hdist := logisticTransportMask_positive T A B Λ η l r L u κ0 κ1 ell s hell v hv
  apply outside_transport_selected T A B Λ η l r L v
  refine Finset.mem_sdiff.mpr ⟨hvV,?_⟩
  intro hBad
  rw [bandDistance_bad T _ _ B v hBad] at hdist
  linarith only [hdist,hτ0]

end
end SilverAudit.Transport
