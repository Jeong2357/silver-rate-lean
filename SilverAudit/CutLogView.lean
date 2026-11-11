-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.LinearGapLog

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 1800000

theorem cutLog_eq_view (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (he : Eligible n h mask) (B Λ : ℝ) :
    let S := markedSchedule n h mask he []
    cutLog n h mask B Λ=Real.log ((prefixMax S.tail+B+Λ)*
      (∏ i : Fin S.count,(prefixMax (S.gaps i)+B))/(∏ i : Fin S.count,(S.steps i-B))) := by
  dsimp only
  let S := markedSchedule n h mask he []
  have hgap : List.ofFn S.gaps++[S.tail]=cutGapLists n h mask [] := markedSchedule_gaps n h mask he []
  have hden := congrArg (fun l : List ℝ => (l.map (fun x => x-B)).prod) S.selected_eq
  simp only [List.map_ofFn,List.prod_ofFn,Function.comp_def] at hden
  unfold cutLog logCost cutMasses cutPivots
  rw [← hgap,paddedGapMasses_ofFn]
  simp only [List.prod_append,List.prod_ofFn,List.prod_singleton]
  rw [← hden]
  congr 1
  ring

/-- The threshold logarithmic upper bound first in terms of the literal
unselected positive mass, before applying its weak rank estimate. -/
theorem threshold_cut_log_raw (n K : ℕ) (h : Fin n → ℝ) (θ B Λ : ℝ)
    (hθ : 2 < θ) (hB : 0 < B) (hBθ : B ≤ θ/2) (hΛ : θ ≤ Λ)
    (hT : ThresholdPrefix n h θ K) :
    rankPaddedLog n h K B Λ-Real.log Λ ≤
      (2*(∑ j ∈ Finset.Ico K n,rankAt n (rankedValue n h) j)+(2*(K : ℝ)+1)*B)/θ := by
  have hbig : ∀ i : Fin n, i.val<K → 2 < rankedValue n h i := fun i hi => hθ.trans_le (hT.selected_ge i hi)
  have he := rankMask_eligible n K h hbig
  let S := markedSchedule n h (rankMask n h K) he []
  have hcount : S.count=K := (rank_cut_mass n K h hT.length_le hbig).1
  have hselected : ∀ i, rankMask n h K i=true → θ ≤ h i := by
    intro i hi
    have hri : ((rankOrder n h).symm i).val<K := by simpa [rankMask] using hi
    have hge := hT.selected_ge ((rankOrder n h).symm i) hri
    have hip : 0 ≤ h i := (by linarith [he i hi])
    simpa only [rankedValue,Equiv.apply_symm_apply,max_eq_left hip] using hge
  have hsteps : ∀ i : Fin S.count, θ ≤ S.steps i := by
    intro i
    have hm : S.steps i ∈ selectedSteps n h (rankMask n h K) := by
      have hm0 : S.steps i ∈ List.ofFn S.steps := List.mem_ofFn.mpr ⟨i,rfl⟩
      exact Eq.mp (congrArg (fun l : List ℝ => S.steps i ∈ l) S.selected_eq) hm0
    obtain ⟨j,hj,heq⟩ := (selectedSteps_mem_iff n h _ (S.steps i)).mp hm
    rw [← heq]
    exact hselected j hj
  have hb := linear_gap_log_upper S.count (fun i => prefixMax (S.gaps i)) S.steps (prefixMax S.tail) B Λ θ
    (fun i => prefixMax_nonneg _) (prefixMax_nonneg _) hB (by linarith) hBθ hsteps hΛ
  have hlog : cutLog n h (rankMask n h K) B Λ=Real.log ((prefixMax S.tail+B+Λ)*
      (∏ i : Fin S.count,(prefixMax (S.gaps i)+B))/(∏ i : Fin S.count,(S.steps i-B))) := cutLog_eq_view n h _ he B Λ
  rw [← hlog] at hb
  let M := (∑ i : Fin S.count,prefixMax (S.gaps i))+prefixMax S.tail
  change cutLog n h (rankMask n h K) B Λ-Real.log Λ ≤ (2*M+(2*(S.count : ℝ)+1)*B)/θ at hb
  rw [hcount] at hb
  have hsum := Finset.sum_le_sum (s := Finset.univ) (f := fun i : Fin S.count => prefixMax (S.gaps i))
    (g := fun i : Fin S.count => positiveMass (S.gaps i)) (fun i _ => prefixMax_le_positiveMass _)
  have htail := prefixMax_le_positiveMass S.tail
  have hmass := (rank_cut_mass n K h hT.length_le hbig).2
  have hM : M ≤ ∑ j ∈ Finset.Ico K n,rankAt n (rankedValue n h) j := by dsimp only [M]; nlinarith
  have hnum : 2*M+(2*(K : ℝ)+1)*B ≤ 2*(∑ j ∈ Finset.Ico K n,rankAt n (rankedValue n h) j)+(2*(K : ℝ)+1)*B := by linarith
  exact hb.trans (div_le_div_of_nonneg_right hnum (by linarith))

end
end SilverAudit.Bands
