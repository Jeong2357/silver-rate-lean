-- SPDX-License-Identifier: GPL-3.0-only
import SilverAudit.FloorRefinementBudget

namespace SilverAudit.Bands
open Capacity SignedIntervals Set
noncomputable section
set_option maxHeartbeats 3200000

theorem rank_refinement_budget_of_floor (n K : ℕ) (h : Fin n → ℝ) (θ B Λ δ : ℝ)
    (hB : 2 ≤ B) (hθ : B < θ) (hΛ : 0 < Λ) (hδ : 0 ≤ δ)
    (hT : ThresholdPrefix n h θ K)
    (hphi : ∀ v : ℝ,0 ≤ v → ArcCost.phi v ≤ (1+δ)*(v+B))
    (hfloor : ScheduleCutFloor (List.ofFn h) Λ) :
    rankRefinementBudget n h K B Λ ≤ rankPaddedLog n h K B Λ-Real.log Λ+δ*((K : ℝ)+1) := by
  have hbig : ∀ i : Fin n,i.val<K → 2 < rankedValue n h i :=
    fun i hi => lt_of_le_of_lt hB (hθ.trans_le (hT.selected_ge i hi))
  have he := rankMask_eligible n K h hbig
  let S := markedSchedule n h (rankMask n h K) he []
  have hcount : S.count=K := (rank_cut_mass n K h hT.length_le hbig).1
  have hsteps : ∀ i : Fin S.count,B < S.steps i := by
    intro i
    have hm0 : S.steps i ∈ List.ofFn S.steps := List.mem_ofFn.mpr ⟨i,rfl⟩
    have hm : S.steps i ∈ selectedSteps n h (rankMask n h K) :=
      Eq.mp (congrArg (fun l : List ℝ => S.steps i ∈ l) S.selected_eq) hm0
    obtain ⟨j,hj,hval⟩ := (selectedSteps_mem_iff n h _ (S.steps i)).mp hm
    rw [← hval]
    have hri : ((rankOrder n h).symm j).val<K := by simpa [rankMask] using hj
    have hval' := hθ.trans_le (hT.selected_ge ((rankOrder n h).symm j) hri)
    simp only [rankedValue,Equiv.apply_symm_apply] at hval'
    rcases lt_max_iff.mp hval' with hh | hh
    · exact hh
    · linarith
  have hsched : Glue.mixedSchedule S.count S.gaps S.steps S.tail=List.ofFn h := by simpa using S.schedule_eq
  have hfloorS : ScheduleCutFloor (Glue.mixedSchedule S.count S.gaps S.steps S.tail) Λ :=
    Eq.mp (congrArg (fun xs : List ℝ => ScheduleCutFloor xs Λ) hsched.symm) hfloor
  have hf := refinement_budget_finite_of_floor S.count S.gaps S.steps S.tail B Λ δ hB hΛ hsteps hδ hphi hfloorS
  have hg := markedSchedule_gaps n h (rankMask n h K) he []
  have hl := cutLog_eq_view n h (rankMask n h K) he B Λ
  change List.ofFn S.gaps++[S.tail]=_ at hg
  change cutLog n h (rankMask n h K) B Λ=_ at hl
  rw [hg,← hl,hcount] at hf
  exact hf

/-- Effective refinement estimates from a simultaneous cut floor, applicable
to the original schedule's positive-mass cuts as well as its signed cuts. -/
theorem effective_refinement_band_bounds_of_floor (n : ℕ) (h : Fin n → ℝ) (B Λ W u F C L H : ℝ)
    (hB : 2 ≤ B) (hΛ : 0 < Λ) (hu : 0 < u) (hF : 0 ≤ F) (hLH : L ≤ H)
    (hBL : B < Real.exp L) (hpeak : ∃ i : Fin n,Real.exp H < rankedValue n h i)
    (hpoint : ∀ x ∈ Icc L H,∀ K : ℕ,ThresholdPrefix n h (Real.exp x) K →
      ThresholdEstimates n h K (Real.exp x) B Λ W u C)
    (hphi : ∀ v : ℝ,0 ≤ v → ArcCost.phi v ≤ (1+F/u)*(v+B))
    (hfloor : ScheduleCutFloor (List.ofFn h) Λ) :
    ∀ y ∈ Icc (Real.log (Real.exp L-B)) (Real.log (Real.exp H-B)),
      effectiveRefinementBudget n h B Λ y ≤ effectiveRankLog n h B Λ y-Real.log Λ+
        (F/u)*((effectiveRankCount n h B y : ℝ)+1) ∧
      Real.exp (Silver.nu*y)*effectiveRefinementBudget n h B Λ y ≤
        Real.exp (Silver.nu*y)*max (effectiveRankLog n h B Λ y-Real.log Λ) 0+2*F*W/u := by
  intro y hy
  let θ := B+Real.exp y
  let K := strictRankCount n h θ
  have hBp : 0 ≤ B := by linarith
  have hθ : 0 < θ := by dsimp [θ]; linarith [Real.exp_pos y]
  have hx := effective_threshold_in_band B L H y hBp hLH hBL hy
  have hT := strictRankCount_prefix n h θ
  have hcount := hpoint (Real.log θ) hx K (by rw [Real.exp_log hθ]; exact hT)
  rw [Real.exp_log hθ] at hcount
  have hK : 1 ≤ K := by
    obtain ⟨i,hi⟩ := hpeak
    have hθH : θ ≤ Real.exp H := (Real.log_le_iff_le_exp hθ).mp hx.2
    have hiK := (strictRankCount_lt_iff n h θ i).mpr (hθH.trans_lt hi)
    change i.val<K at hiK
    omega
  have hb := rank_refinement_budget_of_floor n K h θ B Λ (F/u) hB
    (by dsimp [θ]; linarith [Real.exp_pos y]) hΛ (div_nonneg hF hu.le) hT hphi hfloor
  have hw := effective_count_weight_bound n K B W y hBp hK hcount.1
  have hweight := mul_le_mul_of_nonneg_left hb (Real.exp_nonneg (Silver.nu*y))
  have hscale := mul_le_mul_of_nonneg_left hw (div_nonneg hF hu.le)
  have hmax := mul_le_mul_of_nonneg_left
    (le_max_left (rankPaddedLog n h K B Λ-Real.log Λ) 0) (Real.exp_nonneg (Silver.nu*y))
  have hid : (F/u)*(2*W)=2*F*W/u := by ring
  rw [hid] at hscale
  exact ⟨hb,by dsimp only [effectiveRefinementBudget,effectiveRankLog,effectiveRankCount,θ,K] at *; nlinarith⟩

end
end SilverAudit.Bands
