-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.InitialRankEnergy

namespace SilverAudit.Bands
open Capacity SignedIntervals Silver
noncomputable section
set_option maxHeartbeats 1800000

/-- The positive initial budget for the actual ranked cut at K, expressed in
the actual effective pivot scale and the proved universal scalar minimum. -/
theorem actual_rank_initial_energy (n K : ℕ) (h : Fin n → ℝ) (B Λ ε : ℝ)
    (hK : K<n) (hB : 2 ≤ B) (hΛ : 0 < Λ) (hstep : B < rankedValue n h ⟨K,hK⟩)
    (hlogcap : Real.log (rankedValue n h ⟨K,hK⟩/Λ) ≤ ε*((K : ℝ)+1))
    (hε : 2*coefficient*ε ≤ minimum) :
    (minimum/2)*((K : ℝ)+1)*rankPaddedWeight n h K B ≤
      rankPaddedPotential n h K B Λ-coefficient*rankPaddedWeight n h K B*
        (rankPaddedLog n h K B Λ-Real.log Λ) := by
  let t := rankedValue n h ⟨K,hK⟩-B
  have ht : 0 < t := sub_pos.mpr hstep
  have hvalue : 0 < rankedValue n h ⟨K,hK⟩ := by linarith
  have hbig : ∀ i : Fin n, i.val<K → 2 < rankedValue n h i := by
    intro i hi
    have hm := rankedValue_antitone n h (show i ≤ ⟨K,hK⟩ from hi.le)
    linarith
  have hsel : ∀ i, rankMask n h K i=true → B < h i := by
    intro i hi
    have hir : ((rankOrder n h).symm i).val<K := by simpa [rankMask] using hi
    have hm := rankedValue_antitone n h (show (rankOrder n h).symm i ≤ ⟨K,hK⟩ from hir.le)
    simp only [rankedValue,Equiv.apply_symm_apply] at hm
    have hh : B < max (h i) 0 := hstep.trans_le hm
    rcases lt_max_iff.mp hh with hh | hz
    · exact hh
    · linarith
  have hcount : (cutMasses n h (rankMask n h K) B Λ).length=K+1 := by
    rw [show (cutMasses n h (rankMask n h K) B Λ).length=(selectedSteps n h (rankMask n h K)).length+1 from
      (paddedGapMasses_length _ B Λ).trans (cutGapLists_length n h _ [])]
    rw [rankMask_selected_length n K h hK.le]
  have hp : 0 < (cutPivots n h (rankMask n h K) B).prod :=
    list_product_positive _ (cutPivots_positive n h _ B hsel)
  have hprod : t^K ≤ (cutPivots n h (rankMask n h K) B).prod := by
    unfold cutPivots
    rw [rankMask_selected_prod n K h hK.le hbig]
    have hc : (∏ j ∈ Finset.range K,t)=t^K := by simp
    rw [← hc]
    apply Finset.prod_le_prod
    · intro j hj
      exact ht.le
    · intro j hj
      have hjK := Finset.mem_range.mp hj
      have hjn : j<n := hjK.trans_le hK.le
      rw [rankAt,dif_pos hjn]
      have hm := rankedValue_antitone n h (show (⟨j,hjn⟩ : Fin n) ≤ ⟨K,hK⟩ from hjK.le)
      dsimp only [t]
      linarith
  have hlog : Real.log t-Real.log Λ ≤ ε*((K : ℝ)+1) := by
    have htt : t ≤ rankedValue n h ⟨K,hK⟩ := by dsimp only [t]; linarith
    have hm := Real.log_le_log ht htt
    rw [Real.log_div hvalue.ne' hΛ.ne'] at hlogcap
    linarith
  have he := initial_energy_lower (cutMasses n h (rankMask n h K) B Λ)
    (cutPivots n h (rankMask n h K) B) K t Λ ε ht hΛ
    (cutMasses_positive n h _ B Λ (by linarith) hΛ.le) hcount hp hprod hlog
  have hfactor : minimum/2 ≤ minimum-coefficient*ε := by linarith
  have hscaled := mul_le_mul_of_nonneg_right hfactor
    (mul_nonneg (by positivity : 0 ≤ (K : ℝ)+1) (Real.rpow_nonneg ht.le nu))
  unfold rankPaddedWeight rankPaddedLog rankPaddedPotential cutLog cutPotential
  rw [rankAt,dif_pos hK]
  dsimp only [t] at he hscaled
  nlinarith

end
end SilverAudit.Bands
