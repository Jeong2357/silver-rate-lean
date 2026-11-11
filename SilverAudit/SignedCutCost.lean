-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.CutViewGaps
import SilverAudit.RankCutStates

namespace SilverAudit.Bands
open Capacity SignedIntervals
noncomputable section
set_option maxHeartbeats 1800000

def cutPhiCost (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (Λ : ℝ) : ℝ :=
  ((cutMasses n h mask 0 Λ).map ArcCost.phi).prod/(cutPivots n h mask 2).prod

theorem paddedGapMasses_ofFn (k : ℕ) (gaps : Fin k → List ℝ) (tail : List ℝ) (B Λ : ℝ) :
    paddedGapMasses (List.ofFn gaps++[tail]) B Λ=
      List.ofFn (fun i => prefixMax (gaps i)+B)++[prefixMax tail+B+Λ] := by
  rw [paddedGapMasses_append _ [tail] B Λ (by simp)]
  simp only [List.map_ofFn,Function.comp_def,paddedGapMasses]

theorem cutPhiCost_eq_mixed (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (he : Eligible n h mask) (Λ : ℝ) :
    let S := markedSchedule n h mask he []
    cutPhiCost n h mask Λ=Glue.mixedQ S.count (fun i => prefixMax (S.gaps i)) S.steps Λ (prefixMax S.tail) := by
  dsimp only
  let S := markedSchedule n h mask he []
  have hgap : List.ofFn S.gaps++[S.tail]=cutGapLists n h mask [] := markedSchedule_gaps n h mask he []
  have hden := congrArg (fun l : List ℝ => (l.map (fun x => x-2)).prod) S.selected_eq
  simp only [List.map_ofFn,List.prod_ofFn,Function.comp_def] at hden
  unfold cutPhiCost cutMasses cutPivots
  rw [← hgap,paddedGapMasses_ofFn]
  simp only [add_zero,List.map_append,List.prod_append,List.map_ofFn,List.prod_ofFn,List.map_singleton,List.prod_singleton,Function.comp_def]
  rw [← hden]
  unfold Glue.mixedQ
  rw [Finset.prod_div_distrib]
  rw [add_comm (prefixMax S.tail) Λ]
  ring

theorem cutPhiCost_positive (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (he : Eligible n h mask)
    (Λ : ℝ) (hΛ : 1 ≤ Λ) : 0 < cutPhiCost n h mask Λ := by
  rw [cutPhiCost_eq_mixed n h mask he Λ]
  exact Glue.mixedQ_positive _ _ _ (fun i => prefixMax_nonneg _) (markedSchedule n h mask he []).selected
    Λ _ hΛ (prefixMax_nonneg _)

/-- The actual signed-gap phi cost, without replacing negative steps by
positive mass, obeys the mixed worst-case lower bound. -/
theorem signed_cut_worstCase_lower (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (he : Eligible n h mask)
    (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ENNReal.ofReal ((Λ-1)/(cutPhiCost n h mask Λ)^2) ≤ Problem.worstCase (List.ofFn h) := by
  let S := markedSchedule n h mask he []
  have hbound := ((Glue.mixed_lower_bound S.count S.gaps S.steps S.selected S.tail).2 Λ hΛ).1
  have hseq : Glue.mixedSchedule S.count S.gaps S.steps S.tail=List.ofFn h := by simpa using S.schedule_eq
  rw [hseq] at hbound
  rw [cutPhiCost_eq_mixed n h mask he Λ]
  exact hbound

theorem small_error_signed_cut_floor (n : ℕ) (h : Fin n → ℝ) (mask : Fin n → Bool) (he : Eligible n h mask)
    (Λ : ℝ) (hΛ : 2 ≤ Λ)
    (herror : Problem.worstCase (List.ofFn h) ≤ ENNReal.ofReal (1/(2*Λ))) : Λ ≤ cutPhiCost n h mask Λ := by
  have hΛ0 : 0 < Λ := by linarith
  have hpos := cutPhiCost_positive n h mask he Λ (by linarith)
  have hbound := (signed_cut_worstCase_lower n h mask he Λ (by linarith)).trans herror
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_ofReal (div_nonneg (by linarith) (sq_nonneg _)),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/(2*Λ))] at hr
  have hprod := (div_le_div_iff₀ (sq_pos_of_pos hpos) (by linarith : 0 < 2*Λ)).mp hr
  nlinarith

end
end SilverAudit.Bands
